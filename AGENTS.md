# AGENTS.md

The estate's mathematical foundations kit (ADR-0026): law-checked
abstractions rooted in category theory, algebra, and graph theory.

## The contract
- **Laws are the API**: every trait ships its laws as executable tests
  in the same commit. A trait without its law harness does not merge.
- **Claims state their proof tier**: `construction` (sealed witnesses
  where structure makes the property true by construction),
  `property-test` (law harness over the instance's sample domain), or
  `lean` (A3 proofs). No tier, no claim in the docs.
- **Exactness over approximation**: float operations that cannot honor
  a law (naive f64 addition is not associative) are excluded from
  law-carrying abstractions; route them to algo-accum / type-kit.
- L0 leaf: zero estate dependencies. no_std, no allocation on law
  paths, tier-A lints, no unsafe.
- Every crate ships src/oracle.rs and proptest differential tests.
