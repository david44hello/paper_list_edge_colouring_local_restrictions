# The List Edge Colouring Conjecture Holds for Distinct Incident 3-Lists

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/LHMKV.MSCMQ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25821409  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25821408

## Abstract

The list edge colouring conjecture asserts that every finite loopless multigraph G admitting a proper ordinary k-edge colouring can be properly edge coloured from arbitrary fixed lists of k colours per edge. Focusing primarily on k = 3, we establish a unified family of local incident-list and reserved-matching criteria under which the conjecture holds, together with necessary repetition and girth bounds on any counterexample and sharp loss bounds. First, lists of size three suffice whenever incident edges have distinct lists, both for every three-edge-colourable multigraph and for every bridgeless cubic multigraph without assuming an ordinary three-edge colouring; we also give a general k-colour union condition and off-matching criteria on bridgeless cubic multigraphs. Second, fixing one matching class N of a proper ordinary three-edge colouring of G and directing the complementary paths and even cycles F = G − N, we mark a matching edge when its list equals that of the departing edge of F at some degree-three endpoint and call an edge of F joining endpoints of marked edges a contact. We prove list sufficiency for chains of repeated lists without triples under a reserve-propagation test, for noncrossing internal marks (with no external marks, or with acyclic external marks having one regular end), for arbitrary pairs of marks, for arbitrarily many marks with at most one direct gap per strong component, for arbitrarily long ordered runs of contacts, for separated contacts (at most one contact incidence per mark) on all paths and even cycles even when all nearby lists coincide, and for consecutive contacts along path decompositions when each mark has at most one end meeting contacts (plus specified stars and short alternating cycles). Every counterexample must contain a cycle and, writing g for its girth and T and R for the numbers of degree-three vertices with three and exactly two equal incident lists respectively, must satisfy 3T + R ≥ max{9, 3g/2 − 3} (and 3T + R ≥ 10 when g ≥ 7). Finally, we give an exact parity test for prescribed requests, a sharp twelve-vertex common-list triangle threshold forcing a bad unmarked end over a four-colour palette, and sharp simultaneous one-third upper bounds on bad unmarked edges and bad ends. The unrestricted list edge colouring conjecture remains open. One component of the paper—the reduction of separated contacts on even cycles in Part VI—is computer-assisted via an exact finite enumeration of 1,278 inclusion-minimal six-bit relations, specified in full by pseudocode in the finite-reduction section of Part VI for independent reproduction; all other proofs are entirely by hand.

## Contents

- `paper/list_edge_colouring_local_restrictions_v1.pdf`: the paper (v1, 111 pages).
- `paper/list_edge_colouring_local_restrictions_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 04:46:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982406** (`2026-12-31 06:22:43 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
