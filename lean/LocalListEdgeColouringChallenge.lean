-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalListEdgeColouring.Defs
public import LocalListEdgeColouring.PaperDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Comparator Challenge File for *The List Edge Colouring Conjecture Holds for Distinct Incident 3-Lists* (v1)

Imports only pure definitions (`LocalListEdgeColouring.Defs`, `LocalListEdgeColouring.PaperDefs`)
and declares all 16 compared theorems of `LocalListEdgeColouring.Statements` with open proof bodies
for independent verification by `lake comparator`.
-/

@[expose] public section

namespace LocalListEdgeColouring

namespace Paper

open scoped BigOperators

theorem theorem_3_1_distinct_three_colorable
    {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]
    (G : Multigraph V E) (L : E → Finset C)
    (hL : ∀ e, (L e).card = 3)
    (hdist : G.DistinctIncidentLists L)
    (h3col : G.IsKColorable 3) :
    G.ListsSuffice L := by
  sorry

theorem theorem_3_1_distinct_bridgeless_cubic
    {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]
    (G : Multigraph V E) (L : E → Finset C)
    (hL : ∀ e, (L e).card = 3)
    (hdist : G.DistinctIncidentLists L)
    (hbridge : G.IsBridgeless)
    (hcubic : G.IsCubic)
    (hPetersen : G.IsBridgeless → G.IsCubic → ∃ N : Finset E, G.IsPerfectMatching N) :
    G.ListsSuffice L := by
  sorry

theorem lemma_3_2_path_runs
    {C : Type*} [DecidableEq C]
    (n : ℕ) (L : Fin n → Finset C) (req : Fin n → C)
    (hL : ∀ i, 2 ≤ (L i).card) (hreq : ∀ i, req i ∈ L i) :
    ∃ c : Fin n → C,
      (∀ i, c i ∈ L i) ∧
      (∀ i (hi : i + 1 < n), c ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ c ⟨i + 1, hi⟩) ∧
      (∀ (h0 : 0 < n), c ⟨0, h0⟩ = req ⟨0, h0⟩) ∧
      (∀ i (hi : i + 1 < n), c ⟨i, Nat.lt_of_succ_lt hi⟩ = req ⟨i + 1, hi⟩ ∨ c ⟨i + 1, hi⟩ = req ⟨i + 1, hi⟩) := by
  sorry

theorem lemma_3_2_cycle_runs
    {C : Type*} [DecidableEq C]
    (n : ℕ) (hn : 2 ≤ n) (L : Fin n → Finset C) (req : Fin n → C)
    (hL : ∀ i, 3 ≤ (L i).card) (hreq : ∀ i, req i ∈ L i)
    (hpar : n % 2 = 0 ∨ ∃ i j : Fin n, req i ≠ req j) :
    ∃ c : Fin n → C,
      (∀ i, c i ∈ L i) ∧
      (∀ i : Fin n, c i ≠ c (cycNext hn i)) ∧
      (∀ i : Fin n, c (cycPrev hn i) = req i ∨ c i = req i) := by
  sorry

theorem theorem_3_3_union
    {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]
    (G : Multigraph V E) (k : ℕ) (hk : 1 ≤ k) (L : E → Finset C)
    (hkcol : G.IsKColorable k)
    (hL : ∀ e, k ≤ (L e).card)
    (hunion : ∀ (v : V) (e : E) (J : Finset E),
      G.Inc v e → (∀ f ∈ J, f ≠ e ∧ G.Inc v f) →
      1 ≤ J.card → J.card ≤ k - 2 →
      (L e ∩ J.biUnion L).card ≤ J.card + 1) :
    G.ListsSuffice L := by
  sorry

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
    G.ListsSuffice L := by
  sorry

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
      A₁ = A₂) := by
  sorry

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
      ∀ (hc : D.isCycle = true), CyclePassesParityTest G F L' R req D hc) := by
  sorry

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
    ∃ c : E → C, G.IsProperListColoring L c ∧ ∀ v, ¬ IsBadEnd G L N O c v := by
  sorry

theorem proposition_48_1_twelve_path :
    G12Path.IsSimple ∧
    G12Path.IsPerfectMatching N12Path ∧
    (∀ e, (L12Path e).card = 3) ∧
    (∀ m : Fin 6, IsMarkedEdge G12Path L12Path N12Path O12Path (Sum.inr m) ↔ m.1 < 3) ∧
    (∀ c, G12Path.IsProperListColoring L12Path c →
      1 ≤ (Finset.univ.filter (fun v => IsBadEnd G12Path L12Path N12Path O12Path c v)).card) ∧
    (G12Path.IsProperListColoring L12Path c12PathWitness ∧
      (Finset.univ.filter (fun v => IsBadEnd G12Path L12Path N12Path O12Path c12PathWitness v)).card = 1) := by
  sorry

theorem proposition_48_1_twelve_cycle :
    G12Cycle.IsSimple ∧
    G12Cycle.IsCubic ∧
    G12Cycle.IsPerfectMatching N12Cycle ∧
    (∀ e, (L12Cycle e).card = 3) ∧
    (∀ m : Fin 6, IsMarkedEdge G12Cycle L12Cycle N12Cycle O12Cycle (Sum.inr m) ↔ m.1 < 3) ∧
    (∀ c, G12Cycle.IsProperListColoring L12Cycle c →
      1 ≤ (Finset.univ.filter (fun v => IsBadEnd G12Cycle L12Cycle N12Cycle O12Cycle c v)).card) ∧
    (G12Cycle.IsProperListColoring L12Cycle c12CycleWitness ∧
      (Finset.univ.filter (fun v => IsBadEnd G12Cycle L12Cycle N12Cycle O12Cycle c12CycleWitness v)).card = 1) := by
  sorry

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
      (∀ u, IsBadEdge G L N O c u → u ∈ CClassTheta G L N O X θ) := by
  sorry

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
      (Finset.univ.filter (fun v => IsBadEnd G L N O c v)).card ≤ 2 * ((CClass G L N O X).card / 3) := by
  sorry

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
      (Finset.univ.filter (fun v => IsBadEnd G L N O c v)).card ≤ 2 * ((∑ θ ∈ X, (S θ).card) / 3)) := by
  sorry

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
      (Finset.univ.filter (fun m => IsBadEdge (GDenseCycle hk heven) (LDenseCycle k) (NDenseCycle k) (ODenseCycle hk heven) (cDenseCycleWitness k) m)).card = k / 2) := by
  sorry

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
      (Finset.univ.filter (fun m => IsBadEdge (GDensePath hk heven) (LDensePath k) (NDensePath k) (ODensePath hk heven) (cDensePathWitness k) m)).card = k / 2) := by
  sorry

end Paper

end LocalListEdgeColouring
