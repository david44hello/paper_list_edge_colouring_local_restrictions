<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Partial formalization of version 1: 15 of 16 checked statements are proved unconditionally (Theorem 3.1 for 3-edge-colourable multigraphs, Lemma 3.2 for directed paths and cycles, Theorem 3.3, Theorem 4.1, Lemma 10.1, Proposition 47.1, Corollary 47.2, Proposition 48.1 for 12-vertex paths and cubic cycles, Theorem 49.1 single-colour and simultaneous one-third bounds, Corollary 49.2, and Proposition 49.3 for `9k`-vertex cubic cycles and `9k+2`-vertex paths), and 1 of 16 checked statements (Theorem 3.1 for bridgeless cubic multigraphs) is proved conditional on Petersen's 1891 theorem supplied as an explicit typed hypothesis (no custom axioms); Sections 5–9, 11–45, and Appendices A–B are not yet formalized (full scope listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the main proof checker built and checked the library | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the 16 compared theorems match their stated Lean declarations in `LocalListEdgeColouringChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_list_edge_colouring_local_restrictions/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: *The List Edge Colouring Conjecture Holds for Distinct Incident 3-Lists*

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_list_edge_colouring_local_restrictions).

Theorem numbers as in version 1 of the paper.

## Scope (Partial Formalization)

This folder contains a **partial** Lean 4 formalization of version 1 of the paper. All **16**
compared statements in `LocalListEdgeColouring/Statements.lean` compile with zero `sorry` and zero
custom axioms: **15** are proved unconditionally from Lean's three standard axioms, and **1**
(`theorem_3_1_distinct_bridgeless_cubic`) is proved conditional on Petersen's 1891 theorem supplied
as an explicit typed hypothesis (`hPetersen : G.IsBridgeless → G.IsCubic → ∃ N, G.IsPerfectMatching N`).

### Formalized and Machine-Checked (16 Compared Statements)

- **Part I — Distinct Incident Lists, Runs, Union Bound, and Directions (Sections 3–4):**
  - Theorem 3.1 (`n:distinct`): 3-edge-colourable multigraphs (unconditional) and bridgeless cubic
    multigraphs (conditional on Petersen's 1891 theorem as a typed hypothesis `hPetersen`).
  - Lemma 3.2 (`n:runs`): both directed paths (`lemma_3_2_path_runs`) and directed cycles
    (`lemma_3_2_cycle_runs`).
  - Theorem 3.3 (`n:union`): general `k`-colour union bound on incident lists.
  - Theorem 4.1 (`n:directions`): oriented 2-factor directions criterion.
- **Part II — Chains of Repeated Lists Without Triples (Section 10):**
  - Lemma 10.1 (`o:unique`): uniqueness and bijectivity of failing patterns on directed cycles.
- **Part VIII — Exact Request Parity, Triangle Threshold, and Sharp One-Third Bounds (Sections 46–49, complete):**
  - Proposition 47.1 (`z:prop:requests`): exact parity characterization for prescribed requests on
    oriented paths and even cycles.
  - Corollary 47.2 (`z:cor:slots`): four-colour contact-component colouring without bad ends.
  - Proposition 48.1 (`z:prop:twelve`): 12-vertex triangle threshold forcing at least one bad end
    and attaining exactly one bad end, proved for both the Hamilton path (`G12Path`) and the cubic
    Hamilton cycle (`G12Cycle`).
  - Theorem 49.1 (`z:thm:third`): both the single admissible colour bound (`theorem_49_1_third_theta`)
    and the simultaneous `⌊|𝒞|/3⌋` bad-edge and `2⌊|𝒞|/3⌋` bad-end bounds (`theorem_49_1_third_bounds`).
  - Corollary 49.2 (`z:cor:smaller`): refined smaller-family one-third bound.
  - Proposition 49.3 (`z:prop:dense`): sharp simultaneous one-third constructions attaining `k` bad
    ends and `k/2` bad edges for every positive even `k`, proved for both the `9k`-vertex connected
    simple cubic Hamilton-cycle family (`GDenseCycle`) and the `9k+2`-vertex connected simple
    Hamilton-path family (`GDensePath`).

### Not Yet Formalized

- **Part I (Sections 5–7):** Theorem 5.1 (`n:support`) and Theorem 5.2 (`n:local`).
- **Part II (Sections 8–9, 11):** Theorem 8.1 (`o:sep`), Theorem 8.2 (`o:chains`), and Lemma 10.2.
- **Part III (Sections 12–14):** Theorems 12.1 (`p:thm:model`), 13.1 (`p:thm:walks`), and 14.1 (`p:thm:paired`).
- **Part IV (Sections 15–29):** Theorems 15.1, 15.2, 16.1, 18.1, 20.1, 24.1, 25.1, 26.1, and Corollaries 21.2 and 22.1.
- **Part V (Sections 30–34):** Theorems 30.1, 30.2, and 34.1.
- **Part VI (Sections 35–40):** Theorems 35.1 and 35.2.
- **Part VII (Sections 41–45):** Theorems 41.1, 41.2, Corollary 41.3, and Proposition 45.1.
- **Appendices A–B:** Word-method and detached-circuit theorems (Theorems A.1, A.3, A.4, A.7, B.1, B.2, B.8; Corollaries A.2, A.8; Proposition B.7).

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the file map and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for
the full statement-by-statement mapping.

## How to Verify

Install [elan](https://github.com/leanprover/elan) (the pinned toolchain is in `lean-toolchain`),
then run from this directory:

```bash
lake build && lake env lean PrintAxioms.lean && lake comparator
```

Expected result: `lake build` succeeds with zero errors, `PrintAxioms.lean` lists all 16 theorems
depending only on Lean's three standard axioms, and `lake comparator` ends with
`Your solution is okay!`.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See the root `LICENSE` file.
