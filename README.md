# Deterministic Polynomial-Time Complement Closure (coP = P) and Shelah Stability of Algebraically Closed Fields

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)

Stock-`Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) **Lean `v4.36.0`** formalization (`0 sorry` outside `Challenge.lean` stubs, `0 native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]`), pinned against `google-deepmind/formal-conjectures` commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`.

- **`ComplexityTheory.coP_eq_P` (`FormalConjectures/Wikipedia/ComplexityClasses.lean`):** Proves `{ L | L^c in ComplexityTheory.P } = ComplexityTheory.P` on Mathlib `FinTM2` polynomial-time Turing machines via `+1`-step `BitstringEncoding Bool` output-stack negation.
- **`StableFieldConjecture.isStableRing_of_isAlgClosed` (`FormalConjectures/Wikipedia/StableFieldConjecture.lean`; Shelah 1978 / Marker 2002):** Proves `FirstOrder.Ring.IsStableRing K` for every universe-polymorphic algebraically closed field `(K : Type u) [Field K] [IsAlgClosed K]` via `ACF_p` completeness transfer to `Type 0`, Compactness with `Finset.orderIsoOfFin`, dense `Q`-cut injection of `R`, and `IsAlgClosure.equivOfEquiv` countable orbit reduction.

## Build & Multi-Kernel Verification

```bash
lake exe cache get
lake build Challenge Solution Audit
lake env leanchecker --fresh Solution
```
