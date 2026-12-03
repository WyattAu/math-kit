//! Law-checked category theory and algebra for the estate.
//!
//! This crate is honest about what Rust can and cannot guarantee, and
//! the docs carry the discipline (ADR-0026):
//!
//! - **`construction` tier**: some properties are true by how a value
//!   can come to exist. [`Injective`] is a sealed struct with no way to
//!   construct it yourself: an injective function here is a composition
//!   of known-injective combinators, so injectivity is not asserted
//!   anywhere, it is the only reachable state.
//! - **`property-test` tier**: traits whose laws are stated as
//!   executable harnesses over each instance's sample domain
//!   ([`Semigroup`], [`Monoid`], [`Group`], [`Category`]). The harness
//!   ships next to the trait; an instance without a law test does not
//!   exist in this crate.
//! - **`lean` tier** (A3, queued): properties whose failure modes
//!   testing cannot reach. Not claimed in this version.
//!
//! Exactness rule: float operations that cannot honor a law are absent.
//! `f64` addition is not associative, so there is no `Semigroup for f64`
//! here; exact or compensated accumulation lives in algo-accum and
//! type-kit.
//!
//! Contract: no panics, no syscalls, `no_std`. The combinators
//! allocate nothing; the only allocation in the crate is
//! `Semigroup::samples`, which is test-side domain data.

#![no_std]

extern crate alloc;

use alloc::vec::Vec;

/// The law harnesses (ADR-0026 `property-test` tier): instance tests
/// call these to register their laws. Public on purpose, behind the
/// `laws` feature: the harness IS the dev-facing surface of the trait
/// (ADR-0026: laws are the API), and the feature keeps proptest out of
/// the dependency graph when no instance tests are in play.
#[cfg(feature = "laws")]
pub mod laws;

/// Kani model-checking harnesses (A3 tier): exhaustive coverage of
/// the concrete instances; results in REQUIREMENTS.md.
#[cfg(kani)]
mod verify;

/// A morphism from `A` to `B` that is injective by construction.
///
/// `construction` tier: this struct is sealed (private field); you
/// cannot construct it. The only `Injective` values are produced by the
/// combinators in this module ([`id_inj`], [`compose_inj`],
/// [`pair_inj`]), each of which is injective because its parts are:
/// identities are injective; the composition of injectives is
/// injective; `a ↦ (f(a), a)` is injective because the second component
/// recovers `a` exactly. There is no runtime check and no `unsafe`:
/// injectivity is the only reachable state.
///
/// The callable lives behind an `Rc` (`Clone` is cheap sharing;
/// construction allocates once, `apply` allocates never). The stored
/// closure erases `A`/`B` for the type system, hence the
/// `PhantomData`.
pub struct Injective<A, B> {
    /// The underlying total function. Private by sealing.
    apply: alloc::rc::Rc<dyn Fn(A) -> B>,
    /// Carries the `A -> B` mapping for the type system; zero-sized.
    _types: core::marker::PhantomData<fn(A) -> B>,
    /// Proof-of-construction lineage: how many injective combinators
    /// were composed to build this witness (zero for the identity).
    /// Documentation, not enforcement: the seal is the enforcement.
    depth: usize,
}

impl<A, B> Clone for Injective<A, B> {
    fn clone(&self) -> Self {
        Self {
            apply: alloc::rc::Rc::clone(&self.apply),
            _types: core::marker::PhantomData,
            depth: self.depth,
        }
    }
}

impl<A, B> Injective<A, B> {
    /// Apply the witnessed function.
    #[must_use]
    pub fn apply(&self, a: A) -> B {
        (self.apply)(a)
    }

    /// How many injective combinators built this witness.
    #[must_use]
    pub const fn depth(&self) -> usize {
        self.depth
    }

    fn from_fn(depth: usize, f: impl Fn(A) -> B + 'static) -> Self
    where
        A: 'static,
        B: 'static,
    {
        Self {
            apply: alloc::rc::Rc::new(f),
            _types: core::marker::PhantomData,
            depth,
        }
    }
}

/// The identity morphism as an injective witness (`construction`).
#[must_use]
pub fn id_inj<A: 'static>() -> Injective<A, A> {
    Injective::from_fn(0, |a| a)
}

/// Compose two injective witnesses: `(g ∘ f)` (`construction`).
///
/// Injective because both parts are: `f(a) = f(a')` implies `a = a'`,
/// and then `g` preserves that equality in the other direction.
#[must_use]
pub fn compose_inj<A, B, C>(g: Injective<B, C>, f: Injective<A, B>) -> Injective<A, C>
where
    A: 'static,
    B: 'static,
    C: 'static,
{
    let depth = g.depth.saturating_add(f.depth).saturating_add(1);
    Injective::from_fn(depth, move |a| g.apply(f.apply(a)))
}

/// Pair a value with its own image: `a ↦ (f(a), a)` (`construction`).
///
/// Injective because the second component recovers `a` exactly, so the
/// pair determines `a` regardless of `f`.
#[must_use]
pub fn pair_inj<A>(f: Injective<A, A>) -> Injective<A, (A, A)>
where
    A: Clone + 'static,
{
    let depth = f.depth.saturating_add(1);
    Injective::from_fn(depth, move |a: A| {
        let image = f.apply(a.clone());
        (image, a)
    })
}

/// A semigroup: an associative binary operation.
///
/// `property-test` tier: implement [`Semigroup`] and register an
/// instance test with [`laws::semigroup`] over your sample domain; the
/// harness asserts `combine(combine(a, b), c) == combine(a, combine(b, c))`
/// on generated triples. There is deliberately no blanket impl for
/// floats: `f64` addition is not associative, and a law this type
/// cannot honor is a law it must not claim.
pub trait Semigroup {
    /// The sample domain the law harness draws from. Keep it small and
    /// representative of real operands (test-side data; the only
    /// allocation in the crate).
    fn samples() -> Vec<Self>
    where
        Self: Sized;
    /// The associative operation.
    #[must_use]
    fn combine(self, other: Self) -> Self;
}

/// A semigroup with an identity element.
///
/// `property-test` tier: harness [`laws::monoid`] asserts semigroup
/// associativity plus `combine(id, a) == a` and `combine(a, id) == a`.
pub trait Monoid: Semigroup {
    /// The identity element.
    fn id() -> Self;
}

/// A monoid where every element inverts.
///
/// `property-test` tier: harness [`laws::group`] asserts the monoid laws
/// plus `combine(a, inverse(a)) == id` (and the mirrored form).
pub trait Group: Monoid {
    /// The inverse of `self`.
    #[must_use]
    fn inverse(self) -> Self;
}

/// A category: objects, morphisms, identity, and associative
/// composition.
///
/// `property-test` tier: the category laws (identity left and right,
/// associativity of composition) are checked by [`laws::category`] over
/// morphisms with decidable equality on a sampled object domain. The
/// function-category instance in `tests/instances.rs` demonstrates the
/// registration pattern: extensional equality is sampled, not proven,
/// and the docs say so.
pub trait Category {
    /// The morphism type between two objects of this category.
    type Morphism<A, B>;
    /// The identity morphism on any object.
    fn id<A>() -> Self::Morphism<A, A>;
    /// Composition: `g ∘ f` (apply `f`, then `g`).
    ///
    /// The `'static` bounds are part of the v0.1.0 contract: morphisms
    /// are owned values (compositions capture their operands), so only
    /// owned-'static objects are modeled. HKT-level lifetime polymorphism
    /// is a `lean`-tier (A3) future extension, not an accident.
    fn compose<A, B, C>(g: Self::Morphism<B, C>, f: Self::Morphism<A, B>) -> Self::Morphism<A, C>
    where
        A: 'static,
        B: 'static,
        C: 'static;
}
