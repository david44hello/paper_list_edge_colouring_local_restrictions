# What to Read — Lean 4 Partial Formalization

The comments above the compared theorems name all hypotheses. All other comments of the library,
also those at the head of a file, are short descriptions. They do not always repeat each
hypothesis. What is proved is the Lean statement below the comment.

Theorem numbers refer to version 1 of *The List Edge Colouring Conjecture Holds for Distinct
Incident 3-Lists*.

## Scope at a Glance (Partial Formalization)

This repository contains a **partial** Lean 4 formalization covering **16** compared theorems,
propositions, corollaries, and lemmas in `LocalListEdgeColouring/Statements.lean` (mirrored
verbatim with `sorry` bodies in `LocalListEdgeColouringChallenge.lean` for independent comparison).

- **Proved without `sorry` or custom axioms (16 compared statements: 15 unconditional, 1 conditional):**
  - **Part I — Distinct Incident Lists, Runs, Union Bound, and Directions (Sections 3–4):**
    - Theorem 3.1 (`n:distinct`): 3-edge-colourable multigraphs (`theorem_3_1_distinct_three_colorable`,
      unconditional) and bridgeless cubic multigraphs (`theorem_3_1_distinct_bridgeless_cubic`,
      conditional on Petersen's 1891 theorem supplied as the explicit typed hypothesis
      `hPetersen : G.IsBridgeless → G.IsCubic → ∃ N, G.IsPerfectMatching N`).
    - Lemma 3.2 (`n:runs`): directed paths (`lemma_3_2_path_runs`) and directed cycles
      (`lemma_3_2_cycle_runs`).
    - Theorem 3.3 (`n:union`): general `k`-colour union bound on incident lists.
    - Theorem 4.1 (`n:directions`): oriented 2-factor directions criterion.
  - **Part II — Chains of Repeated Lists Without Triples (Section 10):**
    - Lemma 10.1 (`o:unique`): uniqueness and bijectivity of failing patterns on directed cycles.
  - **Part VIII — Exact Request Parity, Triangle Threshold, and Sharp One-Third Bounds (Sections 46–49, complete):**
    - Proposition 47.1 (`z:prop:requests`), Corollary 47.2 (`z:cor:slots`), Proposition 48.1
      (`z:prop:twelve`, both 12-vertex Hamilton path and cubic Hamilton cycle), Theorem 49.1
      (`z:thm:third`, both single admissible colour `θ` and simultaneous one-third bounds),
      Corollary 49.2 (`z:cor:smaller`), and Proposition 49.3 (`z:prop:dense`, both `9k`-vertex
      cubic Hamilton cycle and `9k + 2`-vertex Hamilton path families).

- **Not yet formalized in Lean:**
  - Part I Sections 5–7 (Theorems 5.1 and 5.2).
  - Part II Sections 8–9 and 11 (Theorems 8.1 and 8.2, Lemma 10.2).
  - Parts III–VII (Sections 12–45).
  - Appendices A–B (word-method and detached-circuit sections).

## File Map

| File | Role |
| --- | --- |
| `LocalListEdgeColouring/Defs.lean` | Core finite loopless multigraph definitions, proper/list colourings, matchings, connectivity, bridgelessness, oriented subgraphs, directed components, cyclic indices, and compiled non-vacuous witnesses (`parallelPair`, `triangle`). |
| `LocalListEdgeColouring/PaperDefs.lean` | Shared pure definitions (`matchListAt`, `otherOfPair`, `dirCycNext`, `IsRigidGap`, `GapValidTrans`, `IsMarkedEdge`, `IsBadEnd`, `IsBadEdge`, `IsActiveUnmarked`, `CyclePassesParityTest`, `ContactAdj`, `CClass`, `CClassTheta`, `tentPre`, `G12Path`, `G12Cycle`, `GDenseCycle`, `GDensePath`, etc.) imported by both `Statements.lean` and `LocalListEdgeColouringChallenge.lean`. |
| `LocalListEdgeColouring/Core.lean` | Proof of Lemma 3.2 (`n:runs`, paths and cycles), maximum-degree-two decomposition (`maxDegTwo_decomp`), and oriented subgraph decomposition (`oriented_decomp`). |
| `LocalListEdgeColouring/PartI_Distinct.lean` | One-loss matching completion, component colouring assembly, Theorem 3.1 (`n:distinct`, 3-edge-colourable case), and Theorem 3.3 (`n:union`). |
| `LocalListEdgeColouring/PartI_Directions.lean` | Pair extension/trimming helpers and star-digraph colouring (`color_star_digraph`). |
| `LocalListEdgeColouring/PartI_DirectionsMain.lean` | Proof of Theorem 4.1 (`n:directions`) and Theorem 3.1 (`n:distinct`, bridgeless cubic case with Petersen typed hypothesis). |
| `LocalListEdgeColouring/PartII_ChainsHelpers.lean` | Proof of Lemma 10.1 (`o:unique`) and functional digraph reconciliation helper. |
| `LocalListEdgeColouring/PartVIII_Requests.lean` | Rigid and non-rigid gap transition calculus (`rigid_gap_trans`, `nonrigid_gap_common_out`). |
| `LocalListEdgeColouring/PartVIII_Sharp.lean` | Core 9-vertex triangle block obstruction (`block_triangle_obstruction`) and proof of Proposition 48.1 (`z:prop:twelve`, both path and cubic cycle). |
| `LocalListEdgeColouring/PartVIII_Main.lean` | Parity lemma (`even_changes_of_two_values`) and exact single-cycle request parity characterization (`cycle_requests_iff`). |
| `LocalListEdgeColouring/PartVIII_Third.lean` | Proof of Proposition 47.1 (`z:prop:requests`), Corollary 47.2 (`z:cor:slots`), Theorem 49.1 (`z:thm:third`, single-θ and simultaneous bounds), and Corollary 49.2 (`z:cor:smaller`). |
| `LocalListEdgeColouring/PartVIII_Dense.lean` | Proof of Proposition 49.3 (`z:prop:dense`, `9k`-vertex cubic Hamilton cycle family). |
| `LocalListEdgeColouring/PartVIII_DensePath.lean` | Proof of Proposition 49.3 (`z:prop:dense`, `9k + 2`-vertex Hamilton path family). |
| `LocalListEdgeColouring/Statements.lean` | Single entry point re-exporting all 16 compared statements with full hypothesis comments; uses private imports for proof modules so elaboration matches `LocalListEdgeColouringChallenge.lean` exactly. |
| `LocalListEdgeColouring.lean` | Root library entry point importing `LocalListEdgeColouring.Statements`. |
| `LocalListEdgeColouringChallenge.lean` | Comparator challenge module importing only pure definitions (`Defs`, `PaperDefs`) and declaring all 16 compared theorems with `:= by sorry`. |
| `PrintAxioms.lean` | Runs `#check` and `#print axioms` on all 16 compared theorems. |
| `comparator.json` | Configuration for `lake comparator` checking all 16 theorems against `LocalListEdgeColouringChallenge.lean`. |

## Assumptions and External Results

- **Zero custom axioms:** Every one of the 16 compared theorems in
  `LocalListEdgeColouring/Statements.lean` depends only on Lean's three standard axioms.
- **One explicit typed hypothesis:** `theorem_3_1_distinct_bridgeless_cubic` takes Petersen's
  1891 theorem (`hPetersen : G.IsBridgeless → G.IsCubic → ∃ N, G.IsPerfectMatching N`) as an
  explicit hypothesis parameter. The remaining 15 compared statements require no external
  hypotheses.

## Verification Checks

- **Lean 4 (`lake build`):** Builds `LocalListEdgeColouring` and `LocalListEdgeColouringChallenge`
  under Lean `v4.37.1` with zero `sorry` in `LocalListEdgeColouring/` and zero errors.
- **Axiom check (`PrintAxioms.lean`):** Confirms every one of the 16 compared theorems depends
  strictly on Lean's three standard axioms.
- **Comparator (`lake comparator`):** Confirms that `LocalListEdgeColouring.Statements` proves
  every one of the 16 theorem types declared in `LocalListEdgeColouringChallenge.lean` using only
  permitted standard axioms, and checks the exported proof term with `nanoda` (as well as
  additional external kernels configured during verification).
- **Important note on Comparator scope:** Comparator verifies that the proved Lean theorems match
  the Lean declarations in `LocalListEdgeColouringChallenge.lean` and use only permitted axioms;
  it does not compare Lean statements against English prose in the paper. See `CLAIM_MAP.tsv` for
  the explicit statement-by-statement mapping to version 1 of the paper.
