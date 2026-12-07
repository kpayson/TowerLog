# TowerLog — Lean 4 / Mathlib proof that Σ 1/f_∞(n) converges

f_m(n) = n · lg(n+2) · lg(lg(n+4)) · lg(lg(lg(n+16))) ⋯   (offsets T k = 2↑↑k)
f_∞(n) = n · ∏_{k≥1} lg^(k)(n + T k)

## Files (import order)

| File | Contents |
|---|---|
| `TowerLog/Basic.lean`        | definitions (`T`, `lgIter`, `L`, `f`, `g`), tower facts, S1 (iterated-log monotonicity / lower bounds) |
| `TowerLog/Summability.lean`  | S2 (derivative + mean-value step), S3 (block sums), S5 (assembly): `summable_inv_of_dominates` |
| `TowerLog/Convergence.lean`  | the infinite product converges: `L_k(n) ≤ 1 + 2n/T k`, `summable_logL`, definition of `finf` |
| `TowerLog/Domination.lean`   | `f_le_finf : f m n ≤ finf n` (plus `f_mono_m`, `le_finf`) |
| `TowerLog/Main.lean`         | `summable_inv_finf : Summable (fun n => 1 / finf n)` |

## Building

The project pins Lean 4.26.0 and the matching Mathlib release. From the project
directory, run:

```sh
lake update
lake exe cache get
lake build
```

The Lean source files live under `TowerLog/` to match their `TowerLog.*` imports.

## Build status

The Lean and Mathlib dependencies resolve, and `Basic` and `Convergence`
compile with the pinned versions. `lake build` currently reports proof errors in
`Summability` and `Domination` (including an unknown `pow_le_pow_left`
identifier and an unsolved base case). These source errors are separate from
the environment setup.

Design note: `finf` is defined as `n * exp (Σ' log L_{k+1}(n))` rather than with
`tprod`, because ℝ has no ordered multiplicative-monoid structure in Mathlib, which
would make the domination `∏_{k≤m} ≤ ∏'` awkward. An optional lemma identifying it
with `∏'` is included, commented out, in `Convergence.lean`.
