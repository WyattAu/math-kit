//! Verified instances: each registration is the instance's law test.
//! Claims per instance are in the doc comments (ADR-0026 tiers).

#![cfg(test)]
// Law harnesses: panics via prop_assert are the failure signal.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cat::laws::{self, Callable};
use math_cat::{compose_inj, id_inj, pair_inj, Category, Group, Injective, Monoid, Semigroup};

/// Additive i64: a group (inverse = negation). The sampled domain keeps
/// values small, so wrapping never fires on the law paths.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AddI64(pub i64);

impl Semigroup for AddI64 {
    fn samples() -> Vec<Self> {
        vec![
            Self(0),
            Self(1),
            Self(-1),
            Self(42),
            Self(-42),
            Self(i64::MAX),
            Self(i64::MIN),
        ]
    }
    fn combine(self, other: Self) -> Self {
        Self(self.0.wrapping_add(other.0))
    }
}

impl Monoid for AddI64 {
    fn id() -> Self {
        Self(0)
    }
}

impl Group for AddI64 {
    fn inverse(self) -> Self {
        Self(self.0.wrapping_neg())
    }
}

#[test]
fn law_group_add_i64() {
    laws::group::<AddI64>();
}

/// Max-length i64: a semigroup (associative for any total order). No
/// identity element in `i64`, so it is deliberately NOT a `Monoid` -
/// the hierarchy states exactly what holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MaxI64(pub i64);

impl Semigroup for MaxI64 {
    fn samples() -> Vec<Self> {
        vec![
            Self(0),
            Self(1),
            Self(-1),
            Self(42),
            Self(i64::MAX),
            Self(i64::MIN),
        ]
    }
    fn combine(self, other: Self) -> Self {
        Self(self.0.max(other.0))
    }
}

#[test]
fn law_semigroup_max_i64() {
    laws::semigroup::<MaxI64>();
}

/// Cloneable boxed morphism (Box<dyn Fn> is not Clone; the newtype is).
/// `Rc` keeps clone cheap; the law harness is single-threaded.
pub struct BoxFn<A, B>(std::rc::Rc<dyn Fn(A) -> B>);

impl<A, B> Clone for BoxFn<A, B> {
    fn clone(&self) -> Self {
        Self(std::rc::Rc::clone(&self.0))
    }
}

impl<A, B> laws::Callable<A, B> for BoxFn<A, B> {
    fn call(&self, x: A) -> B {
        (self.0)(x)
    }
}

/// The function category on i64 endomorphisms. Morphisms are boxed
/// closures: composition must capture its operands, and `fn` pointers
/// cannot capture. This instance allocates on compose; it is a test
/// instance (the sample domain keeps the law check honest), not a
/// no-allocation primitive. `std` is fine here: integration tests link
/// it, and the L0 leaf's `no_std` lib does not contain this instance.
#[derive(Debug, Clone, Copy, Default)]
pub struct FnCategory;

impl Category for FnCategory {
    type Morphism<A, B> = BoxFn<A, B>;

    fn id<A>() -> Self::Morphism<A, A> {
        BoxFn(std::rc::Rc::new(|x| x))
    }

    fn compose<A: 'static, B: 'static, C: 'static>(
        g: Self::Morphism<B, C>,
        f: Self::Morphism<A, B>,
    ) -> Self::Morphism<A, C> {
        BoxFn(std::rc::Rc::new(move |x| g.call(f.call(x))))
    }
}

#[test]
fn law_category_fn_i64() {
    laws::category::<FnCategory>([
        BoxFn(std::rc::Rc::new(|x| x.wrapping_add(1))),
        BoxFn(std::rc::Rc::new(|x| x.wrapping_mul(3))),
        BoxFn(std::rc::Rc::new(|x| x.wrapping_sub(7))),
    ]);
}

/// `construction`-tier verification: the seal makes injectivity the
/// only reachable state; these tests exercise the combinators to pin
/// behavior (the construction is the proof; see ADR-0026).
#[test]
fn injective_witnesses_compose_and_apply() {
    let id: Injective<i64, i64> = id_inj();
    assert_eq!(id.apply(7), 7);
    assert_eq!(id.depth(), 0);

    // pair the identity: a ↦ (a, a). The image equals the original,
    // which the second component recovers.
    let paired = pair_inj(id_inj());
    let (image, original) = paired.apply(7);
    assert_eq!((image, original), (7, 7), "pair_inj preserves the value");
    assert_eq!(paired.depth(), 1);
    // Clone shares the callable: the clone applies identically.
    assert_eq!(paired.clone().apply(3), paired.apply(3));

    // compose pair-of-pairs over the pair object: pair_inj over
    // (i64, i64) needs a witness on that object, supplied by pairing
    // the pair identity. Types line up as A = i64, B = (i64, i64),
    // C = ((i64, i64), (i64, i64)).
    let g = pair_inj(id_inj::<(i64, i64)>());
    let composed = compose_inj(g, paired);
    // f(9) = (9, 9); g((9, 9)) = ((9, 9), (9, 9))
    let ((inner_image, inner_original), outer_original) = composed.apply(9);
    assert_eq!(
        (inner_image, inner_original, outer_original),
        (9, 9, (9, 9)),
        "composition applies f then g"
    );
    assert_eq!(composed.depth(), 3, "pair + pair + compose lineage");
}
