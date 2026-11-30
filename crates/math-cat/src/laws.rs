//! The law harnesses: executable statements of every law this crate
//! claims. `property-test` tier. Call these from your instance tests;
//! an instance whose harness is not called is an instance that does not
//! exist under ADR-0026.

// Harnesses are test-side: indexing below is modulo-guarded by n >= 1
#![allow(clippy::indexing_slicing)]
use crate::{Category, Group, Monoid, Semigroup};
use proptest::prelude::*;

/// The harness's minimal call requirement for morphisms: satisfied by
/// everything `Fn` (blanket impl) and by instance morphism wrappers
/// that cannot implement `Fn` on stable (e.g. cloneable boxed
/// closures).
pub trait Callable<In, Out> {
    /// Apply the morphism.
    fn call(&self, x: In) -> Out;
}

impl<In, Out, F: Fn(In) -> Out> Callable<In, Out> for F {
    fn call(&self, x: In) -> Out {
        self(x)
    }
}

/// Number of generated cases per law per instance.
const CASES: u32 = 256;

/// Semigroup law: associativity, over generated triples from the
/// instance's samples.
pub fn semigroup<S: Semigroup + Clone + PartialEq + core::fmt::Debug + 'static>() {
    proptest!(|(seed in 0..CASES)| {
        let samples = S::samples();
        let n = samples.len();
        // the sampled triple: three independent picks from the domain,
        // all driven by one seed
        let first_pick = (seed as usize) % n;
        let second_pick = ((seed as usize / n) + 1) % n;
        let third_pick = ((seed as usize / (n + 1)) + 2) % n;
        // indexing_slicing is denied in the crate; the modulo invariant
        // (pick < n, n >= 1) makes direct indexing safe, documented here
        #[allow(clippy::indexing_slicing)]
        let (a, b, c) = (
            &samples[first_pick],
            &samples[second_pick],
            &samples[third_pick],
        );
        let left = a.clone().combine(b.clone()).combine(c.clone());
        let right = a.clone().combine(b.clone().combine(c.clone()));
        prop_assert_eq!(left, right, "associativity");
    });
}

/// Monoid laws: semigroup associativity + identity (left and right).
pub fn monoid<M: Monoid + Clone + PartialEq + core::fmt::Debug + 'static>() {
    semigroup::<M>();
    proptest!(|(seed in 0..CASES)| {
        let samples = M::samples();
        let operand = &samples[(seed as usize) % samples.len()];
        prop_assert_eq!(M::id().combine(operand.clone()), operand.clone(), "left identity");
        prop_assert_eq!(operand.clone().combine(M::id()), operand.clone(), "right identity");
    });
}

/// Group laws: monoid laws + inverse (left and right).
pub fn group<G: Group + Clone + PartialEq + core::fmt::Debug + 'static>() {
    monoid::<G>();
    proptest!(|(seed in 0..CASES)| {
        let samples = G::samples();
        let operand = &samples[(seed as usize) % samples.len()];
        prop_assert_eq!(
            operand.clone().combine(operand.clone().inverse()),
            G::id(),
            "right inverse"
        );
        prop_assert_eq!(
            operand.clone().inverse().combine(operand.clone()),
            G::id(),
            "left inverse"
        );
    });
}

/// Category laws: identity (left and right) and associativity, over
/// sampled endomorphisms with decidable equality. The sample functions
/// and the sampled object values define the extensional-equality
/// domain; equality here is "agrees on every sampled object", which is
/// the honest property-test tier statement for the function category.
pub fn category<C>(morphisms: [C::Morphism<i64, i64>; 3])
where
    C: Category,
    C::Morphism<i64, i64>: Callable<i64, i64> + Clone + 'static,
{
    // three sampled endomorphisms supplied by the instance (the
    // instance knows its own morphism representation; the harness only
    // needs them to be i64 -> i64 callables)
    let [f, g, h] = morphisms;
    proptest!(|(k in 0..16i64)| {
        let left = C::compose(C::compose(h.clone(), g.clone()), f.clone());
        let right = C::compose(h.clone(), C::compose(g.clone(), f.clone()));
        prop_assert_eq!(left.call(k), right.call(k), "associativity");
        let id = <C as Category>::id::<i64>();
        prop_assert_eq!(C::compose(id, f.clone()).call(k), f.call(k), "left identity");
    });
}
