# Axiom and Verification Audit

Theorem numbers refer to version 1 of *The List Edge Colouring Conjecture Holds for Distinct
Incident 3-Lists*.

## Summary

- **Toolchain:** Lean `v4.37.1` (`leanprover/lean4:v4.37.1`) with Mathlib `v4.37.1`.
- **Options:** `autoImplicit = false`, `relaxedAutoImplicit = false`.
- **Compared declarations:** 16 theorems, propositions, corollaries, and lemmas in
  `LocalListEdgeColouring/Statements.lean`, mirrored verbatim with `sorry` bodies in
  `LocalListEdgeColouringChallenge.lean` and listed in `comparator.json` (15 unconditional,
  1 conditional on Petersen's 1891 theorem supplied as an explicit typed hypothesis `hPetersen`).
- **`sorry` count in proof library (`LocalListEdgeColouring/`):** `0`.
- **Custom `axiom` declarations:** `0`.
- **Cited external axioms:** `0` (`hPetersen` in `theorem_3_1_distinct_bridgeless_cubic` is an
  explicit typed hypothesis parameter, not a custom `axiom`).
- **Own steps assumed:** `0` (`NONE`).
- **Axioms used by all 16 compared theorems (`PrintAxioms.lean`):** strictly Lean's three standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Audited Declarations (`LocalListEdgeColouring/Statements.lean`)

| # | Declaration (`LocalListEdgeColouring.Paper.*`) | Paper Reference (v1) | Axioms / Hypotheses |
| --- | --- | --- | --- |
| 1 | `theorem_3_1_distinct_three_colorable` | Theorem 3.1 (`n:distinct`, 3-edge-colourable) | Standard three only |
| 2 | `theorem_3_1_distinct_bridgeless_cubic` | Theorem 3.1 (`n:distinct`, bridgeless cubic) | Standard three + typed `hPetersen` |
| 3 | `lemma_3_2_path_runs` | Lemma 3.2 (`n:runs`, path) | Standard three only |
| 4 | `lemma_3_2_cycle_runs` | Lemma 3.2 (`n:runs`, cycle) | Standard three only |
| 5 | `theorem_3_3_union` | Theorem 3.3 (`n:union`) | Standard three only |
| 6 | `theorem_4_1_directions` | Theorem 4.1 (`n:directions`) | Standard three only |
| 7 | `lemma_10_1_unique_failing_pattern` | Lemma 10.1 (`o:unique`) | Standard three only |
| 8 | `proposition_47_1_requests` | Proposition 47.1 (`z:prop:requests`) | Standard three only |
| 9 | `corollary_47_2_slots` | Corollary 47.2 (`z:cor:slots`) | Standard three only |
| 10 | `proposition_48_1_twelve_path` | Proposition 48.1 (`z:prop:twelve`, path) | Standard three only |
| 11 | `proposition_48_1_twelve_cycle` | Proposition 48.1 (`z:prop:twelve`, cubic cycle) | Standard three only |
| 12 | `theorem_49_1_third_theta` | Theorem 49.1 (`z:thm:third`, single `θ`) | Standard three only |
| 13 | `theorem_49_1_third_bounds` | Theorem 49.1 (`z:thm:third`, simultaneous 1/3) | Standard three only |
| 14 | `corollary_49_2_smaller` | Corollary 49.2 (`z:cor:smaller`) | Standard three only |
| 15 | `proposition_49_3_dense_cycle` | Proposition 49.3 (`z:prop:dense`, `9k` cycle) | Standard three only |
| 16 | `proposition_49_3_dense_path` | Proposition 49.3 (`z:prop:dense`, `9k+2` path) | Standard three only |

## Verification Results

- **Full library build:** `lake build LocalListEdgeColouring LocalListEdgeColouringChallenge` succeeded with zero errors.
- **Native replay:** `LEAN_NUM_THREADS=1 lake env leanchecker LocalListEdgeColouring` passed.
- **Axiom check:** `lake env lean PrintAxioms.lean` confirmed 16/16 compared theorems depend strictly on Lean's three standard axioms.
- **Standard Comparator (`comparator.json`):** Lean default kernel and bundled `nanoda_bin 0.4.31` both accepted (`Your solution is okay!`).
- **Multi-kernel Comparator (bounded external kernels):** all seven checker runs passed (`Lean default`, `leanchecker-paranoid --from-export`, `lean4lean --import`, `con-leche --jobs=4`, `con-ron --jobs=4`, bundled `nanoda_bin 0.4.31`, and standalone `nanoda_bin 0.4.32` — `Your solution is okay!`).
