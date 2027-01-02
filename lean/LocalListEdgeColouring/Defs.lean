-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Relation

import Mathlib.Tactic

/-!
# Core Definitions for *The List Edge Colouring Conjecture Holds for Distinct Incident 3-Lists* (Version 1)

Pure definitions shared by the formalization and `LocalListEdgeColouringChallenge.lean`:
- Finite loopless multigraphs (`Multigraph V E`) where parallel edges are distinct elements of `E`,
- Incidence, degrees, simplicity, cubicity, proper edge colourings, list edge colourings,
  matchings, perfect matchings, reachability, connectivity, bridgelessness, bipartiteness,
  and distinct incident lists,
- Cyclic index successors/predecessors (`cycNext`, `cycPrev`),
- Oriented maximum-degree-two subgraphs (`OrientedSubgraph`) and directed path/cycle components
  (`DirectedComponent`, `DirectedComponent.RespectsOrientation`),
- Compiled non-vacuous witnesses (`parallelPair`, `triangle`).
-/

@[expose] public section

namespace LocalListEdgeColouring

/-- A loopless multigraph with vertex type `V` and edge type `E`. Parallel edges
are distinct elements of `E` sharing the same unordered pair of endpoints. -/
structure Multigraph (V E : Type*) where
  ends : E → Sym2 V
  loopless : ∀ e, ¬ (ends e).IsDiag

namespace Multigraph

variable {V E C : Type*}

/-- Incidence between a vertex `v` and an edge `e`. -/
def Inc (G : Multigraph V E) (v : V) (e : E) : Prop :=
  v ∈ G.ends e

instance [DecidableEq V] (G : Multigraph V E) (v : V) (e : E) : Decidable (G.Inc v e) :=
  inferInstanceAs (Decidable (v ∈ G.ends e))

/-- The other endpoint of an edge `e` incident to `v`. -/
noncomputable def otherEnd (G : Multigraph V E) {v : V} {e : E} (h : G.Inc v e) : V :=
  Sym2.Mem.other h

lemma otherEnd_inc (G : Multigraph V E) {v : V} {e : E} (h : G.Inc v e) :
    G.Inc (G.otherEnd h) e :=
  Sym2.other_mem h

lemma ends_eq_otherEnd (G : Multigraph V E) {v : V} {e : E} (h : G.Inc v e) :
    s(v, G.otherEnd h) = G.ends e :=
  Sym2.other_spec h

lemma otherEnd_ne (G : Multigraph V E) {v : V} {e : E} (h : G.Inc v e) :
    G.otherEnd h ≠ v := by
  intro heq
  have hdiag : (G.ends e).IsDiag := by
    rw [← G.ends_eq_otherEnd h, heq]
    exact Sym2.mk_isDiag_iff.mpr rfl
  exact G.loopless e hdiag

lemma ends_eq_pair_ne (G : Multigraph V E) {e : E} {u v : V} (h : G.ends e = s(u, v)) :
    u ≠ v := by
  intro heq
  apply G.loopless e
  rw [h, heq]
  exact Sym2.mk_isDiag_iff.mpr rfl

lemma exists_ends (G : Multigraph V E) (e : E) : ∃ u v : V, G.ends e = s(u, v) :=
  Sym2.ind (fun u v => ⟨u, v, rfl⟩) (G.ends e)

/-- Edges in a subset `S` incident to vertex `v`. -/
def incEdgesIn [DecidableEq V] (G : Multigraph V E) (S : Finset E) (v : V) : Finset E :=
  S.filter (fun e => G.Inc v e)

/-- All edges of `G` incident to vertex `v`. -/
def incEdges [Fintype E] [DecidableEq V] (G : Multigraph V E) (v : V) : Finset E :=
  G.incEdgesIn Finset.univ v

/-- Degree of vertex `v` in `G`. -/
def degree [Fintype E] [DecidableEq V] (G : Multigraph V E) (v : V) : ℕ :=
  (G.incEdges v).card

/-- Degree of vertex `v` in a subset of edges `S`. -/
def degreeIn [DecidableEq V] (G : Multigraph V E) (S : Finset E) (v : V) : ℕ :=
  (G.incEdgesIn S v).card

lemma mem_incEdgesIn [DecidableEq V] {G : Multigraph V E} {S : Finset E} {v : V} {e : E} :
    e ∈ G.incEdgesIn S v ↔ e ∈ S ∧ G.Inc v e := by
  simp [incEdgesIn]

lemma mem_incEdges [Fintype E] [DecidableEq V] {G : Multigraph V E} {v : V} {e : E} :
    e ∈ G.incEdges v ↔ G.Inc v e := by
  simp [incEdges, incEdgesIn]

/-- A multigraph is simple if no two distinct edges have the same endpoints. -/
def IsSimple (G : Multigraph V E) : Prop :=
  ∀ e₁ e₂, G.ends e₁ = G.ends e₂ → e₁ = e₂

/-- A multigraph is cubic if every vertex has degree 3. -/
def IsCubic [Fintype E] [DecidableEq V] (G : Multigraph V E) : Prop :=
  ∀ v, G.degree v = 3

/-- Proper edge colouring of the whole multigraph. -/
def IsProperColoring {α : Type*} (G : Multigraph V E) (c : E → α) : Prop :=
  ∀ v e₁ e₂, e₁ ≠ e₂ → G.Inc v e₁ → G.Inc v e₂ → c e₁ ≠ c e₂

/-- Proper edge colouring restricted to a subset of edges `S`. -/
def IsProperColoringOn {α : Type*} (G : Multigraph V E) (S : Finset E) (c : E → α) : Prop :=
  ∀ v e₁ e₂, e₁ ∈ S → e₂ ∈ S → e₁ ≠ e₂ → G.Inc v e₁ → G.Inc v e₂ → c e₁ ≠ c e₂

/-- `G` admits a proper ordinary `k`-edge colouring. -/
def IsKColorable (G : Multigraph V E) (k : ℕ) : Prop :=
  ∃ c : E → Fin k, G.IsProperColoring c

/-- Proper edge colouring from edge lists `L`. -/
def IsProperListColoring (G : Multigraph V E) (L : E → Finset C) (c : E → C) : Prop :=
  (∀ e, c e ∈ L e) ∧ G.IsProperColoring c

/-- The lists `L` suffice if `G` admits a proper list edge colouring from `L`. -/
def ListsSuffice (G : Multigraph V E) (L : E → Finset C) : Prop :=
  ∃ c : E → C, G.IsProperListColoring L c

/-- A subset of edges `N` is a matching if no two distinct edges in `N` share a vertex. -/
def IsMatching (G : Multigraph V E) (N : Finset E) : Prop :=
  ∀ v e₁ e₂, e₁ ∈ N → e₂ ∈ N → G.Inc v e₁ → G.Inc v e₂ → e₁ = e₂

/-- A matching covering every vertex. -/
def IsPerfectMatching (G : Multigraph V E) (N : Finset E) : Prop :=
  G.IsMatching N ∧ ∀ v, ∃ e ∈ N, G.Inc v e

/-- Reachability using only edges in `S`. -/
def ReachableIn (G : Multigraph V E) (S : Finset E) : V → V → Prop :=
  Relation.ReflTransGen (fun u v => ∃ e ∈ S, G.ends e = s(u, v))

/-- `G` is connected if every pair of vertices is reachable. -/
def IsConnected [Fintype E] (G : Multigraph V E) : Prop :=
  ∀ u v, G.ReachableIn Finset.univ u v

/-- `G` is bridgeless if removing any single edge leaves its endpoints reachable. -/
def IsBridgeless [Fintype E] [DecidableEq E] (G : Multigraph V E) : Prop :=
  ∀ e u v, G.ends e = s(u, v) → G.ReachableIn (Finset.univ.erase e) u v

/-- A subgraph `S` is bipartite if its vertices can be 2-coloured with no monochromatic edge in `S`. -/
def IsBipartite (G : Multigraph V E) (S : Finset E) : Prop :=
  ∃ col : V → Bool, ∀ e ∈ S, ∀ u v, G.ends e = s(u, v) → col u ≠ col v

/-- Distinct incident lists condition: any two distinct incident edges have different lists. -/
def DistinctIncidentLists (G : Multigraph V E) (L : E → Finset C) : Prop :=
  ∀ v e₁ e₂, e₁ ≠ e₂ → G.Inc v e₁ → G.Inc v e₂ → L e₁ ≠ L e₂

end Multigraph

/-- Cyclic successor on `Fin n` (for `n ≥ 2`). -/
def cycNext {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩

/-- Cyclic predecessor on `Fin n` (for `n ≥ 2`). -/
def cycPrev {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩

/-- An orientation of a subgraph `F` of maximum degree ≤ 2 in `G`: each edge `e ∈ F`
has a directed pair `dir e = (tail, head)` matching `G.ends e`, with out-degree ≤ 1
and in-degree ≤ 1 at every vertex. -/
structure OrientedSubgraph {V E : Type*} [DecidableEq V] (G : Multigraph V E) (F : Finset E) where
  dir : E → V × V
  ends_eq : ∀ e ∈ F, G.ends e = s((dir e).1, (dir e).2)
  out_le_one : ∀ v, (F.filter (fun e => (dir e).1 = v)).card ≤ 1
  in_le_one : ∀ v, (F.filter (fun e => (dir e).2 = v)).card ≤ 1

/-- A single directed path or directed cycle component inside a subgraph `F`. -/
structure DirectedComponent {V E : Type*} (G : Multigraph V E) (F : Finset E) where
  isCycle : Bool
  vs : List V
  es : List E
  es_ne_nil : es ≠ []
  es_nodup : es.Nodup
  vs_nodup : vs.Nodup
  es_subset : ∀ e ∈ es, e ∈ F
  len_spec : if isCycle then vs.length = es.length ∧ 2 ≤ es.length else vs.length = es.length + 1
  ends_spec : ∀ i (hi : i < es.length),
    let u := vs[i]'(by cases hc : isCycle <;> simp [hc] at len_spec ⊢ <;> omega)
    let w := vs[if isCycle then (i + 1) % es.length else i + 1]'(by
      cases hc : isCycle <;> simp [hc] at len_spec ⊢
      · omega
      · rw [len_spec.1]; exact Nat.mod_lt _ (by omega))
    G.ends (es[i]'hi) = s(u, w)
  closed_in_F : ∀ v ∈ vs, ∀ e ∈ F, G.Inc v e → e ∈ es

/-- A directed component respects an `OrientedSubgraph` if every edge is traversed
in the exact direction of `O.dir`. -/
def DirectedComponent.RespectsOrientation {V E : Type*} [DecidableEq V]
    {G : Multigraph V E} {F : Finset E}
    (C : DirectedComponent G F) (O : OrientedSubgraph G F) : Prop :=
  ∀ i (hi : i < C.es.length),
    let u := C.vs[i]'(by cases hc : C.isCycle <;> have := C.len_spec <;> simp [hc] at this ⊢ <;> omega)
    let w := C.vs[if C.isCycle then (i + 1) % C.es.length else i + 1]'(by
      cases hc : C.isCycle <;> have := C.len_spec <;> simp [hc] at this ⊢
      · omega
      · rw [this.1]; exact Nat.mod_lt _ (by omega))
    O.dir (C.es[i]'hi) = (u, w)

section NonVacuityWitnesses

/-- Non-vacuous non-simple multigraph witness: two vertices joined by two parallel edges. -/
def parallelPair : Multigraph (Fin 2) (Fin 2) where
  ends _ := s(0, 1)
  loopless _ := by decide

lemma parallelPair_not_simple : ¬ parallelPair.IsSimple := by
  intro h
  have : (0 : Fin 2) = 1 := h 0 1 rfl
  exact absurd this (by decide)

lemma parallelPair_two_colorable : parallelPair.IsKColorable 2 :=
  ⟨id, fun _ _ _ hne _ _ => hne⟩

/-- Non-vacuous simple graph witness: the 3-cycle `K₃` on `Fin 3`. -/
def triangle : Multigraph (Fin 3) (Fin 3) where
  ends
    | 0 => s(0, 1)
    | 1 => s(1, 2)
    | 2 => s(2, 0)
  loopless e := by fin_cases e <;> decide

lemma triangle_simple : triangle.IsSimple := by
  intro e₁ e₂ h; fin_cases e₁ <;> fin_cases e₂ <;> simp [triangle] at h ⊢

lemma triangle_three_colorable : triangle.IsKColorable 3 :=
  ⟨id, fun _ _ _ hne _ _ => hne⟩

end NonVacuityWitnesses

end LocalListEdgeColouring
