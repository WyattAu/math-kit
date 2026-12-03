//! Kani verification harnesses (A3 proof tier, model checking).
//!
//! The crate's traits are abstract (`construction`/`property-test`
//! tiers): the laws themselves are stated by the `laws` harnesses over
//! instance sample domains and carried into Lean by math-kit-proofs
//! v0.1.0. What model checking can add is EXHAUSTIVE coverage of the
//! concrete side — the exact arithmetic the kit's registered instances
//! rely on and the sealed `Injective` combinators — over full symbolic
//! domains, which property tests only sample. Run with `cargo kani`
//! from the crate directory; results are recorded in REQUIREMENTS.md.
//!
//! Properties (concrete instances mirroring the registered test
//! instances in `tests/instances.rs`):
//! - P1 semigroup associativity, exact on the full `i64` domain
//!   (wrapping addition and `max` — the two registered shapes).
//! - P2 group identity and inverse, exact under wrapping arithmetic.
//! - P3 category laws (composition agrees with pointwise application,
//!   identity left and right, associativity) on a concrete small
//!   morphism type (wrapping affine maps).
//! - P4 `Injective` witness totality: the sealed combinators are total
//!   and exact on symbolic input, `pair_inj`'s second component
//!   recovers the input, and equal images imply equal inputs.
//!
//! The abstract trait laws (arbitrary instances, arbitrary sample
//! domains) remain claims of the `property-test` tier (`laws` feature)
//! and the Lean tier (math-kit-proofs v0.1.0); kani covers the
//! concrete instances here.
#![allow(dead_code)]

use crate::{Category, Group, Injective, Monoid, Semigroup, compose_inj, id_inj, pair_inj};

/// The wrapping-addition instance, mirroring the registered
/// `AddI64` test instance: `combine` is `i64::wrapping_add`, exact
/// modulo 2⁶⁴, so associativity holds on the FULL domain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct WrappingI64(i64);

impl Semigroup for WrappingI64 {
    fn samples() -> alloc::vec::Vec<Self> {
        // test-side domain data; kani harnesses draw the full domain
        // symbolically instead
        alloc::vec![Self(0)]
    }
    fn combine(self, other: Self) -> Self {
        Self(self.0.wrapping_add(other.0))
    }
}

impl Monoid for WrappingI64 {
    fn id() -> Self {
        Self(0)
    }
}

impl Group for WrappingI64 {
    fn inverse(self) -> Self {
        Self(self.0.wrapping_neg())
    }
}

/// The max instance, mirroring the registered `MaxI64` test instance:
/// associativity of `max` holds for any total order, full domain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MaxI64(i64);

impl Semigroup for MaxI64 {
    fn samples() -> alloc::vec::Vec<Self> {
        alloc::vec![Self(0)]
    }
    fn combine(self, other: Self) -> Self {
        Self(self.0.max(other.0))
    }
}

/// A concrete small morphism: a wrapping affine map `x ↦ m·x + a`.
/// Arithmetic is `i8` — wrapping arithmetic is exact modulo 2⁸, so
/// the category laws hold on the FULL domain, and the narrow width
/// keeps the multiplier's SAT encoding tractable (a 64-bit
/// multiplier stalls bounded model checking; the laws are
/// width-independent, so i8 checks them exhaustively).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Affine {
    /// Multiplier.
    mul: i8,
    /// Addend.
    add: i8,
}

impl Affine {
    /// Pointwise application.
    #[must_use]
    fn apply(self, x: i8) -> i8 {
        x.wrapping_mul(self.mul).wrapping_add(self.add)
    }
}

/// The category of wrapping affine maps: a concrete `Category`
/// instance exercising the trait's composition laws symbolically.
struct AffineCategory;

impl Category for AffineCategory {
    type Morphism<A, B> = Affine;

    fn id<A>() -> Self::Morphism<A, A> {
        Affine { mul: 1, add: 0 }
    }

    fn compose<A, B, C>(g: Self::Morphism<B, C>, f: Self::Morphism<A, B>) -> Self::Morphism<A, C>
    where
        A: 'static,
        B: 'static,
        C: 'static,
    {
        Affine {
            mul: g.mul.wrapping_mul(f.mul),
            add: g.mul.wrapping_mul(f.add).wrapping_add(g.add),
        }
    }
}

/// P1: wrapping-addition semigroup associativity is EXACT on the
/// full `i64` domain (modulo-2⁶⁴ arithmetic is a group under `+`).
#[kani::proof]
fn wrapping_add_semigroup_associativity_is_exact() {
    let a = WrappingI64(kani::any());
    let b = WrappingI64(kani::any());
    let c = WrappingI64(kani::any());
    let left = a.combine(b).combine(c);
    let right = a.combine(b.combine(c));
    assert_eq!(
        left, right,
        "wrapping addition must be associative on the full domain"
    );
}

/// P1: `max` semigroup associativity on the full `i64` domain
/// (the second registered instance shape).
#[kani::proof]
fn max_semigroup_associativity_is_exact() {
    let a = MaxI64(kani::any());
    let b = MaxI64(kani::any());
    let c = MaxI64(kani::any());
    let left = a.combine(b).combine(c);
    let right = a.combine(b.combine(c));
    assert_eq!(
        left, right,
        "max must be associative on the full domain"
    );
}

/// P2: group laws of the wrapping instance — identity left and
/// right, inverse left and right, exact on the full `i64` domain
/// (`wrapping_neg(i64::MIN) == i64::MIN` still cancels modulo 2⁶⁴).
#[kani::proof]
fn wrapping_group_identity_and_inverse_hold() {
    let a = WrappingI64(kani::any());
    let id = WrappingI64::id();
    assert_eq!(id.combine(a), a, "left identity");
    assert_eq!(a.combine(id), a, "right identity");
    assert_eq!(a.combine(a.inverse()), id, "right inverse");
    assert_eq!(a.inverse().combine(a), id, "left inverse");
}

/// P3a: composition agrees with pointwise application, for symbolic
/// maps and a symbolic point. Multipliers are bounded to |mul| ≤ 3 —
/// proving two multiplier factorizations equal is SAT-hard and
/// stalls the solver at full width (see REQUIREMENTS.md bounds);
/// addends stay full-domain `i8`. Plain boolean asserts —
/// `assert_eq!`'s Format machinery also stalls this harness.
#[kani::proof]
fn affine_composition_agrees_with_pointwise_application() {
    type C = AffineCategory;
    let f = Affine {
        mul: kani::any(),
        add: kani::any(),
    };
    kani::assume((-3..=3).contains(&f.mul));
    let g = Affine {
        mul: kani::any(),
        add: kani::any(),
    };
    kani::assume((-3..=3).contains(&g.mul));
    let x: i8 = kani::any();
    let gf = C::compose::<i8, i8, i8>(g, f);
    assert!(
        gf.apply(x) == g.apply(f.apply(x)),
        "compose must agree with pointwise application"
    );
}

/// P3b: identity acts left and right on symbolic maps and points
/// (identity composes via the constant multipliers 1 and 0 — no
/// symbolic multiplier miter, full domain).
#[kani::proof]
fn affine_identity_acts_left_and_right() {
    type C = AffineCategory;
    let f = Affine {
        mul: kani::any(),
        add: kani::any(),
    };
    let x: i8 = kani::any();
    let id = C::id::<i8>();
    assert!(
        C::compose::<i8, i8, i8>(id, f).apply(x) == f.apply(x),
        "left identity"
    );
    assert!(
        C::compose::<i8, i8, i8>(f, id).apply(x) == f.apply(x),
        "right identity"
    );
}

/// P3c: composition is associative for symbolic maps and points.
/// Multipliers bounded to |mul| ≤ 3 (SAT multiplier equivalence is
/// exponential in width; see REQUIREMENTS.md bounds); addends
/// full-domain `i8`.
#[kani::proof]
fn affine_composition_is_associative() {
    type C = AffineCategory;
    let f = Affine {
        mul: kani::any(),
        add: kani::any(),
    };
    kani::assume((-3..=3).contains(&f.mul));
    let g = Affine {
        mul: kani::any(),
        add: kani::any(),
    };
    kani::assume((-3..=3).contains(&g.mul));
    let h = Affine {
        mul: kani::any(),
        add: kani::any(),
    };
    kani::assume((-3..=3).contains(&h.mul));
    let x: i8 = kani::any();
    let left = C::compose::<i8, i8, i8>(C::compose::<i8, i8, i8>(h, g), f);
    let right = C::compose::<i8, i8, i8>(h, C::compose::<i8, i8, i8>(g, f));
    assert!(
        left.apply(x) == right.apply(x),
        "composition must be associative"
    );
}

/// P4: `Injective` witness totality — the sealed combinators are
/// total (no panic path) and exact on symbolic input; `pair_inj`'s
/// second component recovers the input exactly; equal images imply
/// equal inputs (injectivity of the pair witness); lineage depth
/// bookkeeping is exact.
#[kani::proof]
fn injective_witnesses_are_total_and_exact() {
    let x: i64 = kani::any();
    // identity witness
    let id = id_inj::<i64>();
    assert_eq!(id.depth(), 0, "the identity witness has zero depth");
    assert_eq!(
        id.apply(x),
        x,
        "the identity witness must be total and exact"
    );
    // pair witness: a ↦ (a, a); the second component recovers the input
    let paired = pair_inj(id_inj::<i64>());
    let (image, original) = paired.apply(x);
    assert_eq!(image, x, "pair_inj must apply f exactly");
    assert_eq!(original, x, "pair_inj must recover the input exactly");
    assert_eq!(paired.depth(), 1, "pair adds one combinator to the lineage");
    // injectivity of the pair witness: equal images imply equal inputs
    let y: i64 = kani::any();
    let px = paired.apply(x);
    let py = paired.apply(y);
    if px == py {
        assert_eq!(x, y, "pair_inj must be injective on the full domain");
    }
    // composed lineage: pair ∘ pair over the pair object; depth 3
    let g = pair_inj(id_inj::<(i64, i64)>());
    let composed = compose_inj(g, paired);
    let ((inner_image, inner_original), (outer_image, outer_original)) = composed.apply(x);
    assert_eq!(inner_image, x, "composition applies f exactly");
    assert_eq!(inner_original, x, "composition preserves the original");
    assert_eq!(outer_image, x, "g applies to the pair exactly");
    assert_eq!(outer_original, x, "g preserves the pair it consumed");
    assert_eq!(composed.depth(), 3, "pair + pair + compose lineage");
}
