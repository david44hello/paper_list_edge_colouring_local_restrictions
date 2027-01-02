-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalListEdgeColouring.Defs
public import LocalListEdgeColouring.PaperDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import LocalListEdgeColouring.Core
import LocalListEdgeColouring.PartI_Distinct
import LocalListEdgeColouring.PartI_Directions
import LocalListEdgeColouring.PartI_DirectionsMain
import LocalListEdgeColouring.PartII_ChainsHelpers
import LocalListEdgeColouring.PartVIII_Requests
import LocalListEdgeColouring.PartVIII_Sharp
import LocalListEdgeColouring.PartVIII_Main
import LocalListEdgeColouring.PartVIII_Third
import LocalListEdgeColouring.PartVIII_Dense
import LocalListEdgeColouring.PartVIII_DensePath

/-!
# Statements for *The List Edge Colouring Conjecture Holds for Distinct Incident 3-Lists* (Version 1)

This file collects all 16 machine-checked theorems, propositions, corollaries, and lemmas in the
current partial Lean 4 formalization of version 1 of the paper. Every proof below uses only Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no open proofs and zero
custom axioms. One statement (`theorem_3_1_distinct_bridgeless_cubic`) takes Petersen's 1891
theorem on the existence of a perfect matching in a bridgeless cubic multigraph as an explicit
typed hypothesis `hPetersen`; the other 15 statements are completely unconditional.

The comments above the compared theorems name all hypotheses. All other comments of the library,
also those at the head of a file, are short descriptions. They do not always repeat each
hypothesis. What is proved is the Lean statement below the comment.
-/

@[expose] public section

namespace LocalListEdgeColouring

namespace Paper

open scoped BigOperators

/-! ### Part I (Sections 3–4): Distinct Incident Lists, Runs, Union Bound, and Directions -/

/-- **Theorem 3.1 (`n:distinct`, 3-edge-colourable case):**
Given finite types `V`, `E`, `C` with decidable equality, a finite loopless multigraph `G` on
`(V, E)` admitting a proper 3-edge colouring (`h3col`), and edge lists `L : E → Finset C` of size
exactly 3 (`hL`) such that any two distinct incident edges have distinct lists (`hdist`), `G`
admits a proper list edge colouring from `L`. -/
theorem theorem_3_1_distinct_three_colorable
    {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]
    (G : Multigraph V E) (L : E → Finset C)
    (hL : ∀ e, (L e).card = 3)
    (hdist : G.DistinctIncidentLists L)
    (h3col : G.IsKColorable 3) :
    G.ListsSuffice L :=
  LocalListEdgeColouring.theorem_3_1_distinct_three_colorable G L hL hdist h3col

/-- **Theorem 3.1 (`n:distinct`, bridgeless cubic case, conditional on Petersen's theorem):**
Given finite types `V`, `E`, `C` with decidable equality, a finite loopless bridgeless (`hbridge`)
cubic (`hcubic`) multigraph `G` on `(V, E)`, edge lists `L : E → Finset C` of size exactly 3 (`hL`)
with distinct incident lists (`hdist`), and Petersen's 1891 theorem supplied as the explicit typed
hypothesis `hPetersen : G.IsBridgeless → G.IsCubic → ∃ N, G.IsPerfectMatching N`, `G` admits a
proper list edge colouring from `L`. -/
theorem theorem_3_1_distinct_bridgeless_cubic
    {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]
    (G : Multigraph V E) (L : E → Finset C)
    (hL : ∀ e, (L e).card = 3)
    (hdist : G.DistinctIncidentLists L)
    (hbridge : G.IsBridgeless)
    (hcubic : G.IsCubic)
    (hPetersen : G.IsBridgeless → G.IsCubic → ∃ N : Finset E, G.IsPerfectMatching N) :
    G.ListsSuffice L :=
  LocalListEdgeColouring.theorem_3_1_distinct_bridgeless_cubic G L hL hdist hbridge hcubic hPetersen

/-- **Lemma 3.2 (`n:runs`, directed path case):**
Given a type `C` with decidable equality, a path length `n : ℕ`, edge lists `L : Fin n → Finset C`
of size at least 2 (`hL`), and requested colours `req : Fin n → C` with `req i ∈ L i` (`hreq`),
there exists a proper list colouring `c` of the path such that edge `0` (when `0 < n`) receives
`req 0` and every internal vertex `i + 1` sees `req (i + 1)` on either edge `i` or edge `i + 1`. -/
theorem lemma_3_2_path_runs
    {C : Type*} [DecidableEq C]
    (n : ℕ) (L : Fin n → Finset C) (req : Fin n → C)
    (hL : ∀ i, 2 ≤ (L i).card) (hreq : ∀ i, req i ∈ L i) :
    ∃ c : Fin n → C,
      (∀ i, c i ∈ L i) ∧
      (∀ i (hi : i + 1 < n), c ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ c ⟨i + 1, hi⟩) ∧
      (∀ (h0 : 0 < n), c ⟨0, h0⟩ = req ⟨0, h0⟩) ∧
      (∀ i (hi : i + 1 < n), c ⟨i, Nat.lt_of_succ_lt hi⟩ = req ⟨i + 1, hi⟩ ∨ c ⟨i + 1, hi⟩ = req ⟨i + 1, hi⟩) :=
  LocalListEdgeColouring.path_runs_exists n L req hL hreq

/-- **Lemma 3.2 (`n:runs`, directed cycle case):**
Given a type `C` with decidable equality, a cycle length `n ≥ 2` (`hn`), edge lists
`L : Fin n → Finset C` of size at least 3 (`hL`), and requested colours `req : Fin n → C` with
`req i ∈ L i` (`hreq`), assuming either `n` is even or `req` is non-constant (`hpar`), there exists
a proper list colouring `c` of the cycle such that every vertex `i` sees `req i` on either edge
`cycPrev hn i` or edge `i`. -/
theorem lemma_3_2_cycle_runs
    {C : Type*} [DecidableEq C]
    (n : ℕ) (hn : 2 ≤ n) (L : Fin n → Finset C) (req : Fin n → C)
    (hL : ∀ i, 3 ≤ (L i).card) (hreq : ∀ i, req i ∈ L i)
    (hpar : n % 2 = 0 ∨ ∃ i j : Fin n, req i ≠ req j) :
    ∃ c : Fin n → C,
      (∀ i, c i ∈ L i) ∧
      (∀ i : Fin n, c i ≠ c (cycNext hn i)) ∧
      (∀ i : Fin n, c (cycPrev hn i) = req i ∨ c i = req i) :=
  LocalListEdgeColouring.cycle_runs_exists n hn L req hL hreq hpar

/-- **Theorem 3.3 (`n:union`, general `k`-colour union bound):**
Given finite types `V`, `E`, `C` with decidable equality, a finite loopless multigraph `G` on
`(V, E)` admitting a proper `k`-edge colouring (`hkcol`, with `1 ≤ k` via `hk`), and edge lists
`L : E → Finset C` of size at least `k` (`hL`) such that for every incidence `(v, e)` and every
set `J` of `1 ≤ |J| ≤ k - 2` other edges incident to `v`, `|L(e) ∩ ⋃_{f ∈ J} L(f)| ≤ |J| + 1`
(`hunion`), `G` admits a proper list edge colouring from `L`. -/
theorem theorem_3_3_union
    {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]
    (G : Multigraph V E) (k : ℕ) (hk : 1 ≤ k) (L : E → Finset C)
    (hkcol : G.IsKColorable k)
    (hL : ∀ e, k ≤ (L e).card)
    (hunion : ∀ (v : V) (e : E) (J : Finset E),
      G.Inc v e → (∀ f ∈ J, f ≠ e ∧ G.Inc v f) →
      1 ≤ J.card → J.card ≤ k - 2 →
      (L e ∩ J.biUnion L).card ≤ J.card + 1) :
    G.ListsSuffice L :=
  LocalListEdgeColouring.theorem_3_3_union G k hk L hkcol hL hunion

/-- **Theorem 4.1 (`n:directions`, oriented 2-factor directions criterion):**
Given finite types `V`, `E`, `C` with decidable equality, a finite loopless multigraph `G` on
`(V, E)` of maximum degree at most 3 (`hdeg3`), a matching `N` (`hN`) covering every vertex of
degree 3 (`hcov3`), an orientation `O` of `F = univ \ N`, and edge lists `L : E → Finset C` of
size at least 3 (`hL`) such that at every vertex of degree 2 in `F` the departing edge list is not
contained in the matching list `matchListAt G L N v` (`hdep`), and on every odd directed cycle of
`F` respecting `O` either the available departure colours outside `matchListAt` take at least two
distinct values or two consecutive cycle edges have different lists (`hodd`), `G` admits a proper
list edge colouring from `L`. -/
theorem theorem_4_1_directions
    {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]
    (G : Multigraph V E) (L : E → Finset C)
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (N : Finset E) (hN : G.IsMatching N)
    (hcov3 : ∀ v, G.degree v = 3 → ∃ m ∈ N, G.Inc v m)
    (O : OrientedSubgraph G (Finset.univ \ N))
    (hL : ∀ e, 3 ≤ (L e).card)
    (hdep : ∀ v, G.degreeIn (Finset.univ \ N) v = 2 →
      ∀ e ∈ Finset.univ \ N, (O.dir e).1 = v → (L e \ matchListAt G L N v).Nonempty)
    (hodd : ∀ D : DirectedComponent G (Finset.univ \ N), D.RespectsOrientation O →
      ∀ (hc : D.isCycle = true), D.es.length % 2 = 1 →
        (∃ i j : Fin D.es.length,
          ∃ c₁ ∈ L (D.es[i.1]'i.2) \ matchListAt G L N (D.vs[i.1]'(Nat.lt_of_lt_of_eq i.2 (Eq.mp (ite_cond_eq_true _ _ (eq_true hc)) D.len_spec).1.symm)),
          ∃ c₂ ∈ L (D.es[j.1]'j.2) \ matchListAt G L N (D.vs[j.1]'(Nat.lt_of_lt_of_eq j.2 (Eq.mp (ite_cond_eq_true _ _ (eq_true hc)) D.len_spec).1.symm)),
          c₁ ≠ c₂) ∨
        (∃ (hn : 2 ≤ D.es.length) (i : Fin D.es.length),
          L (D.es[i.1]'i.2) ≠ L (D.es[(cycNext hn i).1]'(cycNext hn i).2))) :
    G.ListsSuffice L :=
  LocalListEdgeColouring.theorem_4_1_directions G L hdeg3 N hN hcov3 O hL hdep hodd

/-! ### Part II (Section 10): Unique Failing Pattern on Directed Cycles -/

/-- **Lemma 10.1 (`o:unique`, unique failing pattern on a directed cycle):**
Given a type `C` with decidable equality, a cycle length `m ≥ 1` (`hm`), 3-element lists
`P : Fin m → Finset C` (`hP3`), nonempty forbidden-colour sets `forb j a` for `a ∈ P j`
(`hforb_ne`), the induced pair-transition relation `Rel` (`hRel`), and the failure predicate
`Fails` (`hFails`), on any failing pattern `A` of 2-element subsets `A j ⊆ P j` every step
relation `Rel A j` is a bijection forcing `forb j a = {some b}`, and there is at most one
failing pattern `A`. -/
theorem lemma_10_1_unique_failing_pattern
    {C : Type*} [DecidableEq C]
    (m : ℕ) (hm : 1 ≤ m) (P : Fin m → Finset C) (hP3 : ∀ j, (P j).card = 3)
    (forb : ∀ j : Fin m, C → Finset (Option C))
    (hforb_ne : ∀ j, ∀ a ∈ P j, (forb j a).Nonempty)
    (Rel : (Fin m → Finset C) → (j : Fin m) → C → C → Prop)
    (hRel : ∀ A j a b, Rel A j a b ↔
      a ∈ A j ∧ b ∈ A (dirCycNext hm j) ∧
      ∃ o ∈ forb j a, o ≠ some (otherOfPair (A (dirCycNext hm j)) b))
    (Fails : (Fin m → Finset C) → Prop)
    (hFails : ∀ A, Fails A ↔ ¬ ∃ c : Fin m → C, ∀ j, Rel A j (c j) (c (dirCycNext hm j))) :
    (∀ A : Fin m → Finset C, (∀ j, A j ⊆ P j) → (∀ j, (A j).card = 2) → Fails A →
      ∀ j, ∀ a ∈ A j, ∃! b, Rel A j a b ∧
        (∀ o ∈ forb j a, o = some b)) ∧
    (∀ A₁ A₂ : Fin m → Finset C,
      (∀ j, A₁ j ⊆ P j) → (∀ j, (A₁ j).card = 2) → Fails A₁ →
      (∀ j, A₂ j ⊆ P j) → (∀ j, (A₂ j).card = 2) → Fails A₂ →
      A₁ = A₂) :=
  LocalListEdgeColouring.lemma_o_unique m hm P hP3 forb hforb_ne Rel hRel Fails hFails

/-! ### Part VIII (Sections 46–49): Exact Request Parity, Triangle Threshold, and Sharp One-Third Bounds -/

/-- **Proposition 47.1 (`z:prop:requests`, exact parity test for prescribed requests):**
Given finite types `V`, `E`, `C` with decidable equality and `[Nonempty C]`, a finite loopless
multigraph `G` on `(V, E)`, an oriented subgraph `(F, O)` whose cycle components all have even
length (`heven`), reduced lists `L' : E → Finset C` of size at least 2 on `F` (`hL'`), a set `R`
of degree-2 vertices of `F` (`hRdeg`), and requests `req : V → C` belonging to the departing
reduced list at every vertex of `R` (`hreq`), there exists a proper colouring of `F` from `L'`
satisfying all requests if and only if every directed cycle component `D` of `F` respecting `O`
satisfies `CyclePassesParityTest G F L' R req D hc`. -/
theorem proposition_47_1_requests
    {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]
    [Nonempty C] (G : Multigraph V E) (F : Finset E)
    (O : OrientedSubgraph G F)
    (heven : ∀ D : DirectedComponent G F, D.isCycle = true → D.es.length % 2 = 0)
    (L' : E → Finset C) (hL' : ∀ e ∈ F, 2 ≤ (L' e).card)
    (R : Finset V) (hRdeg : ∀ v ∈ R, G.degreeIn F v = 2)
    (req : V → C)
    (hreq : ∀ v ∈ R, ∀ e ∈ F, (O.dir e).1 = v → req v ∈ L' e) :
    (∃ cF : E → C, (∀ e ∈ F, cF e ∈ L' e) ∧ G.IsProperColoringOn F cF ∧
      (∀ v ∈ R, ∃ e ∈ F, G.Inc v e ∧ cF e = req v)) ↔
    (∀ D : DirectedComponent G F, D.RespectsOrientation O →
      ∀ (hc : D.isCycle = true), CyclePassesParityTest G F L' R req D hc) :=
  LocalListEdgeColouring.proposition_65_1_requests G F O heven L' hL' R hRdeg req hreq

/-- **Corollary 47.2 (`z:cor:slots`, four-colour contact-component colouring without bad ends):**
Given finite types `V`, `E`, `C` with decidable equality and `|C| = 4` (`hC4`), a finite loopless
multigraph `G`, 3-element edge lists `L` (`hL`), a matching `N` (`hN`), an orientation `O` of
`F = univ \ N` with only even cycles (`heven`), and a colour assignment `assign : E → C` on
marked edges (`hassignL`) constant on contact-adjacent marks (`hassignComp`), avoiding the missing
colour of every unmarked edge whose degree-3 departure enters a port of that mark (`hassignAvoid`),
such that each oriented cycle of `F` meets at most two distinct lists of unmarked matching edges
(`hcyc2`), there exists a proper list colouring `c` of `G` from `L` with no bad ends. -/
theorem corollary_47_2_slots
    {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]
    [Fintype C] (hC4 : Fintype.card C = 4)
    (G : Multigraph V E) (L : E → Finset C) (hL : ∀ e, (L e).card = 3)
    (N : Finset E) (hN : G.IsMatching N)
    (O : OrientedSubgraph G (Finset.univ \ N))
    (heven : ∀ D : DirectedComponent G (Finset.univ \ N), D.isCycle = true → D.es.length % 2 = 0)
    (assign : E → C)
    (hassignL : ∀ m, IsMarkedEdge G L N O m → assign m ∈ L m)
    (hassignComp : ∀ m₁ m₂, ContactAdj G L N O m₁ m₂ → assign m₁ = assign m₂)
    (hassignAvoid : ∀ u ∈ N, ¬ IsMarkedEdge G L N O u → ∀ v, G.Inc v u →
      G.degreeIn (Finset.univ \ N) v = 2 → ∀ e ∈ Finset.univ \ N, (O.dir e).1 = v →
      ∀ m, IsMarkedEdge G L N O m → G.Inc (O.dir e).2 m → assign m ∈ L u)
    (hcyc2 : ∀ D : DirectedComponent G (Finset.univ \ N), D.RespectsOrientation O →
      D.isCycle = true →
      ((N.filter (fun u => ¬ IsMarkedEdge G L N O u ∧
        ∃ v ∈ D.vs, G.Inc v u ∧ G.degreeIn (Finset.univ \ N) v = 2)).image L).card ≤ 2) :
    ∃ c : E → C, G.IsProperListColoring L c ∧ ∀ v, ¬ IsBadEnd G L N O c v :=
  LocalListEdgeColouring.corollary_65_2_slots hC4 G L hL N hN O heven assign
    hassignL hassignComp hassignAvoid hcyc2

/-- **Proposition 48.1 (`z:prop:twelve`, 12-vertex Hamilton path threshold and attainment):**
The concrete 12-vertex simple graph `G12Path` with perfect matching `N12Path`, complementary
oriented Hamilton path `O12Path`, and 3-element lists `L12Path` from `Fin 4` has exactly 3 marked
matching edges (`m < 3`), forces at least 1 bad end in every proper list colouring, and attains
exactly 1 bad end via `c12PathWitness`. -/
theorem proposition_48_1_twelve_path :
    G12Path.IsSimple ∧
    G12Path.IsPerfectMatching N12Path ∧
    (∀ e, (L12Path e).card = 3) ∧
    (∀ m : Fin 6, IsMarkedEdge G12Path L12Path N12Path O12Path (Sum.inr m) ↔ m.1 < 3) ∧
    (∀ c, G12Path.IsProperListColoring L12Path c →
      1 ≤ (Finset.univ.filter (fun v => IsBadEnd G12Path L12Path N12Path O12Path c v)).card) ∧
    (G12Path.IsProperListColoring L12Path c12PathWitness ∧
      (Finset.univ.filter (fun v => IsBadEnd G12Path L12Path N12Path O12Path c12PathWitness v)).card = 1) :=
  LocalListEdgeColouring.proposition_66_1_twelve_path

/-- **Proposition 48.1 (`z:prop:twelve`, 12-vertex cubic Hamilton cycle threshold and attainment):**
The concrete 12-vertex simple cubic graph `G12Cycle` with perfect matching `N12Cycle`,
complementary oriented Hamilton cycle `O12Cycle`, and 3-element lists `L12Cycle` from `Fin 4` has
exactly 3 marked matching edges (`m < 3`), forces at least 1 bad end in every proper list
colouring, and attains exactly 1 bad end via `c12CycleWitness`. -/
theorem proposition_48_1_twelve_cycle :
    G12Cycle.IsSimple ∧
    G12Cycle.IsCubic ∧
    G12Cycle.IsPerfectMatching N12Cycle ∧
    (∀ e, (L12Cycle e).card = 3) ∧
    (∀ m : Fin 6, IsMarkedEdge G12Cycle L12Cycle N12Cycle O12Cycle (Sum.inr m) ↔ m.1 < 3) ∧
    (∀ c, G12Cycle.IsProperListColoring L12Cycle c →
      1 ≤ (Finset.univ.filter (fun v => IsBadEnd G12Cycle L12Cycle N12Cycle O12Cycle c v)).card) ∧
    (G12Cycle.IsProperListColoring L12Cycle c12CycleWitness ∧
      (Finset.univ.filter (fun v => IsBadEnd G12Cycle L12Cycle N12Cycle O12Cycle c12CycleWitness v)).card = 1) :=
  LocalListEdgeColouring.proposition_66_1_twelve_cycle

/-- **Theorem 49.1 (`z:thm:third`, single admissible colour `θ` bound):**
Given finite types `V`, `E`, `C` with decidable equality, a finite loopless multigraph `G`,
3-element lists `L` (`hL`), a matching `N` (`hN`), an orientation `O` of `F = univ \ N` with only
even cycles (`heven`), a common 3-element list `X` (`hX`) on all marked edges (`hmarksX`), active
unmarked edges satisfying `L(u) ≠ X` and the departure overlap bound `hactive`, and an admissible
colour `θ ∈ X` (`hθ`, `hadm`), there exists a proper list colouring `c` giving `θ` to all marks,
`L(u) \ X` to every `u ∈ CClassTheta G L N O X θ`, and having all bad edges inside
`CClassTheta G L N O X θ`. -/
theorem theorem_49_1_third_theta
    {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]
    (G : Multigraph V E) (L : E → Finset C)
    (hL : ∀ e, (L e).card = 3)
    (N : Finset E) (hN : G.IsMatching N)
    (O : OrientedSubgraph G (Finset.univ \ N))
    (heven : ∀ D : DirectedComponent G (Finset.univ \ N), D.isCycle = true → D.es.length % 2 = 0)
    (X : Finset C) (hX : X.card = 3)
    (hmarksX : ∀ m, IsMarkedEdge G L N O m → L m = X)
    (hactive : ∀ u, IsActiveUnmarked G L N O u →
      L u ≠ X ∧ ∀ v, G.Inc v u → G.degreeIn (Finset.univ \ N) v = 2 →
        ∀ e ∈ Finset.univ \ N, (O.dir e).1 = v →
          min 2 (X \ L u).card ≤ (L e ∩ (X \ L u)).card)
    (θ : C) (hθ : θ ∈ X)
    (hadm : let Mθ := N.filter (fun m => IsMarkedEdge G L N O m) ∪ CClassTheta G L N O X θ
            ∀ e ∈ Finset.univ \ N,
              2 ≤ (L e \ (Mθ.filter (fun m => ∃ v, G.Inc v m ∧ G.Inc v e)).image
                (@tentPre V E C _ _ _ _ _ ⟨θ⟩ G L N O X θ)).card) :
    ∃ c : E → C,
      G.IsProperListColoring L c ∧
      (∀ m, IsMarkedEdge G L N O m → c m = θ) ∧
      (∀ u ∈ CClassTheta G L N O X θ, c u ∈ L u \ X) ∧
      (∀ u, IsBadEdge G L N O c u → u ∈ CClassTheta G L N O X θ) :=
  LocalListEdgeColouring.theorem_67_1_third_theta G L hL N hN O heven X hX hmarksX hactive θ hθ hadm

/-- **Theorem 49.1 (`z:thm:third`, simultaneous one-third bounds):**
Under the hypotheses of Theorem 49.1 (`hL`, `hN`, `heven`, `hX`, `hmarksX`, `hactive`) with every
`θ ∈ X` admissible (`hadmAll`), there exists a proper list colouring `c` with at most
`⌊|CClass G L N O X| / 3⌋` bad edges and at most `2 ⌊|CClass G L N O X| / 3⌋` bad ends
simultaneously. -/
theorem theorem_49_1_third_bounds
    {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]
    (G : Multigraph V E) (L : E → Finset C)
    (hL : ∀ e, (L e).card = 3)
    (N : Finset E) (hN : G.IsMatching N)
    (O : OrientedSubgraph G (Finset.univ \ N))
    (heven : ∀ D : DirectedComponent G (Finset.univ \ N), D.isCycle = true → D.es.length % 2 = 0)
    (X : Finset C) (hX : X.card = 3)
    (hmarksX : ∀ m, IsMarkedEdge G L N O m → L m = X)
    (hactive : ∀ u, IsActiveUnmarked G L N O u →
      L u ≠ X ∧ ∀ v, G.Inc v u → G.degreeIn (Finset.univ \ N) v = 2 →
        ∀ e ∈ Finset.univ \ N, (O.dir e).1 = v →
          min 2 (X \ L u).card ≤ (L e ∩ (X \ L u)).card)
    (hadmAll : ∀ θ ∈ X,
      let Mθ := N.filter (fun m => IsMarkedEdge G L N O m) ∪ CClassTheta G L N O X θ
      ∀ e ∈ Finset.univ \ N,
        2 ≤ (L e \ (Mθ.filter (fun m => ∃ v, G.Inc v m ∧ G.Inc v e)).image
          (@tentPre V E C _ _ _ _ _ ⟨θ⟩ G L N O X θ)).card) :
    ∃ c : E → C,
      G.IsProperListColoring L c ∧
      (Finset.univ.filter (fun m => IsBadEdge G L N O c m)).card ≤ (CClass G L N O X).card / 3 ∧
      (Finset.univ.filter (fun v => IsBadEnd G L N O c v)).card ≤ 2 * ((CClass G L N O X).card / 3) :=
  LocalListEdgeColouring.theorem_67_1_third_bounds G L hL N hN O heven X hX hmarksX hactive hadmAll

/-- **Corollary 49.2 (`z:cor:smaller`, smaller-family one-third bound):**
Under the hypotheses of Theorem 49.1 (`hL`, `hN`, `heven`, `hX`, `hmarksX`, `hactive`), given
subsets `S θ ⊆ CClassTheta G L N O X θ` (`hSsub`) satisfying the closure (`hSclosed`) and
reduced-list-size-≥-2 (`hSred2`) conditions for every `θ ∈ X`, for each `θ ∈ X` there is a proper
list colouring whose bad edges lie in `S θ`, and there is a proper list colouring with at most
`⌊(∑ θ ∈ X, |S θ|) / 3⌋` bad edges and at most `2 ⌊(∑ θ ∈ X, |S θ|) / 3⌋` bad ends. -/
theorem corollary_49_2_smaller
    {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]
    (G : Multigraph V E) (L : E → Finset C)
    (hL : ∀ e, (L e).card = 3)
    (N : Finset E) (hN : G.IsMatching N)
    (O : OrientedSubgraph G (Finset.univ \ N))
    (heven : ∀ D : DirectedComponent G (Finset.univ \ N), D.isCycle = true → D.es.length % 2 = 0)
    (X : Finset C) (hX : X.card = 3)
    (hmarksX : ∀ m, IsMarkedEdge G L N O m → L m = X)
    (hactive : ∀ u, IsActiveUnmarked G L N O u →
      L u ≠ X ∧ ∀ v, G.Inc v u → G.degreeIn (Finset.univ \ N) v = 2 →
        ∀ e ∈ Finset.univ \ N, (O.dir e).1 = v →
          min 2 (X \ L u).card ≤ (L e ∩ (X \ L u)).card)
    (S : C → Finset E)
    (hSsub : ∀ θ ∈ X, S θ ⊆ CClassTheta G L N O X θ)
    (hSclosed : ∀ θ ∈ X,
      let Mθ := N.filter (fun m => IsMarkedEdge G L N O m) ∪ S θ
      ∀ u ∈ CClassTheta G L N O X θ \ S θ, ∀ v, G.Inc v u →
        G.degreeIn (Finset.univ \ N) v = 2 → ∀ e ∈ Finset.univ \ N, (O.dir e).1 = v →
          (L e ∩ (Mθ.filter (fun m => ∃ w, G.Inc w m ∧ G.Inc w e)).image
            (@tentPre V E C _ _ _ _ _ ⟨θ⟩ G L N O X θ)) = ∅)
    (hSred2 : ∀ θ ∈ X,
      let Mθ := N.filter (fun m => IsMarkedEdge G L N O m) ∪ S θ
      ∀ e ∈ Finset.univ \ N,
        2 ≤ (L e \ (Mθ.filter (fun m => ∃ v, G.Inc v m ∧ G.Inc v e)).image
          (@tentPre V E C _ _ _ _ _ ⟨θ⟩ G L N O X θ)).card) :
    (∀ θ ∈ X, ∃ c : E → C, G.IsProperListColoring L c ∧
      ∀ u, IsBadEdge G L N O c u → u ∈ S θ) ∧
    (∃ c : E → C, G.IsProperListColoring L c ∧
      (Finset.univ.filter (fun m => IsBadEdge G L N O c m)).card ≤ (∑ θ ∈ X, (S θ).card) / 3 ∧
      (Finset.univ.filter (fun v => IsBadEnd G L N O c v)).card ≤ 2 * ((∑ θ ∈ X, (S θ).card) / 3)) :=
  LocalListEdgeColouring.corollary_67_2_smaller G L hL N hN O heven X hX hmarksX hactive S
    hSsub hSclosed hSred2

/-- **Proposition 49.3 (`z:prop:dense`, `9k`-vertex cubic Hamilton cycle family):**
For every positive (`hk`) even (`heven`) natural number `k`, the explicit graph `GDenseCycle hk heven`
is a connected simple cubic graph on `9 * k` vertices with perfect matching `NDenseCycle k`,
complementary oriented Hamilton cycle `ODenseCycle hk heven`, 3-element lists `LDenseCycle k`, and
`3 * (k / 2)` unmarked matching edges, where every proper list colouring has at least `k` bad ends
and at least `k / 2` bad edges, attained simultaneously by `cDenseCycleWitness k`. -/
theorem proposition_49_3_dense_cycle {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    Fintype.card (DenseCycleV k) = 9 * k ∧
    (GDenseCycle hk heven).IsConnected ∧
    (GDenseCycle hk heven).IsSimple ∧
    (GDenseCycle hk heven).IsCubic ∧
    (GDenseCycle hk heven).IsPerfectMatching (NDenseCycle k) ∧
    (∀ e, (LDenseCycle k e).card = 3) ∧
    (Finset.univ.filter (fun m => m ∈ NDenseCycle k ∧
      ¬ IsMarkedEdge (GDenseCycle hk heven) (LDenseCycle k) (NDenseCycle k) (ODenseCycle hk heven) m)).card = 3 * (k / 2) ∧
    (∀ c, (GDenseCycle hk heven).IsProperListColoring (LDenseCycle k) c →
      k ≤ (Finset.univ.filter (fun v => IsBadEnd (GDenseCycle hk heven) (LDenseCycle k) (NDenseCycle k) (ODenseCycle hk heven) c v)).card ∧
      k / 2 ≤ (Finset.univ.filter (fun m => IsBadEdge (GDenseCycle hk heven) (LDenseCycle k) (NDenseCycle k) (ODenseCycle hk heven) c m)).card) ∧
    ((GDenseCycle hk heven).IsProperListColoring (LDenseCycle k) (cDenseCycleWitness k) ∧
      (Finset.univ.filter (fun v => IsBadEnd (GDenseCycle hk heven) (LDenseCycle k) (NDenseCycle k) (ODenseCycle hk heven) (cDenseCycleWitness k) v)).card = k ∧
      (Finset.univ.filter (fun m => IsBadEdge (GDenseCycle hk heven) (LDenseCycle k) (NDenseCycle k) (ODenseCycle hk heven) (cDenseCycleWitness k) m)).card = k / 2) :=
  LocalListEdgeColouring.proposition_67_3_dense_cycle hk heven

/-- **Proposition 49.3 (`z:prop:dense`, `9k + 2`-vertex Hamilton path family):**
For every positive (`hk`) even (`heven`) natural number `k`, the explicit graph `GDensePath hk heven`
is a connected simple graph on `9 * k + 2` vertices with perfect matching `NDensePath k`,
complementary oriented Hamilton path `ODensePath hk heven`, 3-element lists `LDensePath k`, and
`3 * (k / 2)` active unmarked matching edges, where every proper list colouring has at least `k`
bad ends and at least `k / 2` bad edges, attained simultaneously by `cDensePathWitness k`. -/
theorem proposition_49_3_dense_path {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    Fintype.card (DensePathV k) = 9 * k + 2 ∧
    (GDensePath hk heven).IsConnected ∧
    (GDensePath hk heven).IsSimple ∧
    (GDensePath hk heven).IsPerfectMatching (NDensePath k) ∧
    (∀ e, (LDensePath k e).card = 3) ∧
    (Finset.univ.filter (fun m => IsActiveUnmarked (GDensePath hk heven) (LDensePath k) (NDensePath k) (ODensePath hk heven) m)).card = 3 * (k / 2) ∧
    (∀ c, (GDensePath hk heven).IsProperListColoring (LDensePath k) c →
      k ≤ (Finset.univ.filter (fun v => IsBadEnd (GDensePath hk heven) (LDensePath k) (NDensePath k) (ODensePath hk heven) c v)).card ∧
      k / 2 ≤ (Finset.univ.filter (fun m => IsBadEdge (GDensePath hk heven) (LDensePath k) (NDensePath k) (ODensePath hk heven) c m)).card) ∧
    ((GDensePath hk heven).IsProperListColoring (LDensePath k) (cDensePathWitness k) ∧
      (Finset.univ.filter (fun v => IsBadEnd (GDensePath hk heven) (LDensePath k) (NDensePath k) (ODensePath hk heven) (cDensePathWitness k) v)).card = k ∧
      (Finset.univ.filter (fun m => IsBadEdge (GDensePath hk heven) (LDensePath k) (NDensePath k) (ODensePath hk heven) (cDensePathWitness k) m)).card = k / 2) :=
  LocalListEdgeColouring.proposition_67_3_dense_path hk heven

end Paper

end LocalListEdgeColouring
