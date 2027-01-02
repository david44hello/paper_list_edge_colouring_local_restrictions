-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalListEdgeColouring.PartI_Directions
public import LocalListEdgeColouring.PaperDefs

import Mathlib.Tactic

/-!
# Part I (Section 4 Main Results): Theorem 4.1 (`n:directions`) and Theorem 3.1 (`n:distinct`, Case 2)
-/

@[expose] public section

namespace LocalListEdgeColouring

section DirectionsMain

variable {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]

lemma matchListAt_eq_of_mem {G : Multigraph V E} {L : E → Finset C} {N : Finset E}
    (hN : G.IsMatching N) {m : E} (hm : m ∈ N) {v : V} (hv : G.Inc v m) :
    matchListAt G L N v = L m := by
  have hex : ∃ m' ∈ N, G.Inc v m' := ⟨m, hm, hv⟩
  simp only [matchListAt, dif_pos hex]
  have hspec := Classical.choose_spec hex
  rw [hN v _ m hspec.1 hm hspec.2 hv]

lemma matchListAt_eq_empty {G : Multigraph V E} {L : E → Finset C} {N : Finset E}
    {v : V} (hno : ∀ m ∈ N, ¬ G.Inc v m) :
    matchListAt G L N v = ∅ := by
  have hnot : ¬ ∃ m ∈ N, G.Inc v m := fun ⟨m, hm, hv⟩ => hno m hm hv
  simp [matchListAt, hnot]

/-- Helper: build an `OrientedSubgraph G F` from any decomposition `cs` of a max-degree-≤ 2 subgraph `F`. -/
lemma exists_orientedSubgraph_of_maxDegTwo (G : Multigraph V E) (F : Finset E)
    (hdeg : ∀ v, G.degreeIn F v ≤ 2) :
    Nonempty (OrientedSubgraph G F) := by
  classical
  obtain ⟨cs, hcov, hdisj⟩ := maxDegTwo_decomp G F hdeg
  by_cases hFmt : F = ∅
  · subst hFmt
    by_cases hV : Nonempty V
    · exact ⟨⟨fun _ => (Classical.arbitrary V, Classical.arbitrary V), fun _ h => by simp at h,
        fun _ => by simp, fun _ => by simp⟩⟩
    · exact ⟨⟨fun e => (Classical.choose (G.exists_ends e), Classical.choose (G.exists_ends e)),
        fun _ h => by simp at h, fun _ => by simp, fun _ => by simp⟩⟩
  · obtain ⟨e₀, _⟩ := Finset.ne_empty_iff_nonempty.mp hFmt
    obtain ⟨u₀, v₀, _⟩ := G.exists_ends e₀
    have huniq : ∀ k₁ k₂ (hk₁ : k₁ < cs.length) (hk₂ : k₂ < cs.length) (e : E),
        e ∈ (cs[k₁]'hk₁).es → e ∈ (cs[k₂]'hk₂).es → k₁ = k₂ := by
      intro k₁ k₂ hk₁ hk₂ e he₁ he₂
      by_contra hne
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem he₁
      have hbound : i₁ < (cs[k₁]'hk₁).vs.length := by
        cases hc : (cs[k₁]'hk₁).isCycle <;> have := (cs[k₁]'hk₁).len_spec <;> simp [hc] at this ⊢ <;> omega
      have hinc1 : G.Inc ((cs[k₁]'hk₁).vs[i₁]'hbound) ((cs[k₁]'hk₁).es[i₁]'hi₁) := by
        rw [(cs[k₁]'hk₁).inc_iff_endpoints]; exact Or.inl rfl
      obtain ⟨i₂, hi₂, heq⟩ := List.getElem_of_mem he₂
      have hinc2 : G.Inc ((cs[k₁]'hk₁).vs[i₁]'hbound) ((cs[k₂]'hk₂).es[i₂]'hi₂) := by rw [heq]; exact hinc1
      rw [(cs[k₂]'hk₂).inc_iff_endpoints] at hinc2
      have hv₂ : (cs[k₁]'hk₁).vs[i₁]'hbound ∈ (cs[k₂]'hk₂).vs := by
        rcases hinc2 with h | h <;> rw [h] <;> exact List.getElem_mem _
      exact hdisj k₁ k₂ hk₁ hk₂ hne _ (List.getElem_mem hbound) hv₂
    have hloc : ∀ e ∈ F, ∃ (k : Fin cs.length) (i : Fin (cs[k.1]'k.2).es.length),
        (cs[k.1]'k.2).es[i.1]'i.2 = e := by
      intro e he
      obtain ⟨D, hD, heD⟩ := hcov e he
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hD
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem heD
      exact ⟨⟨k, hk⟩, ⟨i, hi⟩, heq⟩
    let edgeDir : ∀ (D : DirectedComponent G F) (i : Fin D.es.length), V × V := fun D i =>
      (D.vs[i.1]'(by cases hc : D.isCycle <;> have := D.len_spec <;> simp [hc] at this ⊢ <;> omega),
       D.vs[if D.isCycle then (i.1 + 1) % D.es.length else i.1 + 1]'(by
         cases hc : D.isCycle <;> have := D.len_spec <;> simp [hc] at this ⊢
         · omega
         · rw [this.1]; exact Nat.mod_lt _ (by omega)))
    let dir : E → V × V := fun e =>
      if h : e ∈ F then
        let k := Classical.choose (hloc e h)
        let i := Classical.choose (Classical.choose_spec (hloc e h))
        edgeDir (cs[k.1]'k.2) i
      else (u₀, v₀)
    have hdir_at : ∀ (k : Fin cs.length) (i : Fin (cs[k.1]'k.2).es.length),
        dir ((cs[k.1]'k.2).es[i.1]'i.2) = edgeDir (cs[k.1]'k.2) i := by
      intro k i
      have heF : (cs[k.1]'k.2).es[i.1]'i.2 ∈ F := (cs[k.1]'k.2).es_subset _ (List.getElem_mem _)
      simp only [dir, dif_pos heF]
      have hspec := Classical.choose_spec (Classical.choose_spec (hloc _ heF))
      have heq : ∀ (k₁ k₂ : Fin cs.length) (i₁ : Fin (cs[k₁.1]'k₁.2).es.length)
          (i₂ : Fin (cs[k₂.1]'k₂.2).es.length),
          (cs[k₁.1]'k₁.2).es[i₁.1]'i₁.2 = (cs[k₂.1]'k₂.2).es[i₂.1]'i₂.2 →
          edgeDir (cs[k₁.1]'k₁.2) i₁ = edgeDir (cs[k₂.1]'k₂.2) i₂ := by
        intro k₁ k₂ i₁ i₂ hs
        have hk : k₁ = k₂ := Fin.ext (huniq k₁.1 k₂.1 k₁.2 k₂.2 _
          (by rw [← hs]; exact List.getElem_mem _) (List.getElem_mem _))
        subst hk
        have hi : i₁ = i₂ := (List.nodup_iff_injective_getElem.mp (cs[k₁.1]'k₁.2).es_nodup) (a₁ := i₁) (a₂ := i₂) hs
        subst hi; rfl
      exact heq _ k _ i hspec
    refine ⟨⟨dir, ?_, ?_, ?_⟩⟩
    · intro e he
      obtain ⟨k, i, rfl⟩ := hloc e he
      rw [hdir_at k i]
      exact (cs[k.1]'k.2).ends_spec i.1 i.2
    · intro v
      rw [Finset.card_le_one]
      intro e₁ h₁ e₂ h₂
      rw [Finset.mem_filter] at h₁ h₂
      obtain ⟨k₁, i₁, rfl⟩ := hloc e₁ h₁.1
      obtain ⟨k₂, i₂, rfl⟩ := hloc e₂ h₂.1
      rw [hdir_at k₁ i₁] at h₁
      rw [hdir_at k₂ i₂] at h₂
      have hv1 : v ∈ (cs[k₁.1]'k₁.2).vs := by rw [← h₁.2]; exact List.getElem_mem _
      have hv2 : v ∈ (cs[k₂.1]'k₂.2).vs := by rw [← h₂.2]; exact List.getElem_mem _
      have hk : k₁ = k₂ := by
        ext; by_contra hne; exact hdisj k₁.1 k₂.1 k₁.2 k₂.2 hne v hv1 hv2
      subst hk
      have hbound1 : i₁.1 < (cs[k₁.1]'k₁.2).vs.length := by
        cases hc : (cs[k₁.1]'k₁.2).isCycle <;> have := (cs[k₁.1]'k₁.2).len_spec <;> simp [hc] at this ⊢ <;> omega
      have hbound2 : i₂.1 < (cs[k₁.1]'k₁.2).vs.length := by
        cases hc : (cs[k₁.1]'k₁.2).isCycle <;> have := (cs[k₁.1]'k₁.2).len_spec <;> simp [hc] at this ⊢ <;> omega
      have hvs_eq : (cs[k₁.1]'k₁.2).vs[i₁.1]'hbound1 = (cs[k₁.1]'k₁.2).vs[i₂.1]'hbound2 := h₁.2.trans h₂.2.symm
      have hi : i₁.1 = i₂.1 := by
        have := (List.nodup_iff_injective_getElem.mp (cs[k₁.1]'k₁.2).vs_nodup)
          (a₁ := ⟨i₁.1, hbound1⟩) (a₂ := ⟨i₂.1, hbound2⟩) hvs_eq
        simpa using this
      congr 1
    · intro v
      rw [Finset.card_le_one]
      intro e₁ h₁ e₂ h₂
      rw [Finset.mem_filter] at h₁ h₂
      obtain ⟨k₁, i₁, rfl⟩ := hloc e₁ h₁.1
      obtain ⟨k₂, i₂, rfl⟩ := hloc e₂ h₂.1
      rw [hdir_at k₁ i₁] at h₁
      rw [hdir_at k₂ i₂] at h₂
      have hv1 : v ∈ (cs[k₁.1]'k₁.2).vs := by rw [← h₁.2]; exact List.getElem_mem _
      have hv2 : v ∈ (cs[k₂.1]'k₂.2).vs := by rw [← h₂.2]; exact List.getElem_mem _
      have hk : k₁ = k₂ := by
        ext; by_contra hne; exact hdisj k₁.1 k₂.1 k₁.2 k₂.2 hne v hv1 hv2
      subst hk
      have hvs_eq := h₁.2.trans h₂.2.symm
      have hbound1 : (if (cs[k₁.1]'k₁.2).isCycle then (i₁.1 + 1) % (cs[k₁.1]'k₁.2).es.length else i₁.1 + 1) < (cs[k₁.1]'k₁.2).vs.length := by
        have hi1 := i₁.2
        cases hcyc : (cs[k₁.1]'k₁.2).isCycle <;> have hsp := (cs[k₁.1]'k₁.2).len_spec <;> simp [hcyc] at hsp ⊢
        · omega
        · rw [hsp.1]; exact Nat.mod_lt _ (by omega)
      have hbound2 : (if (cs[k₁.1]'k₁.2).isCycle then (i₂.1 + 1) % (cs[k₁.1]'k₁.2).es.length else i₂.1 + 1) < (cs[k₁.1]'k₁.2).vs.length := by
        have hi2 := i₂.2
        cases hcyc : (cs[k₁.1]'k₁.2).isCycle <;> have hsp := (cs[k₁.1]'k₁.2).len_spec <;> simp [hcyc] at hsp ⊢
        · omega
        · rw [hsp.1]; exact Nat.mod_lt _ (by omega)
      have hidx_eq : (if (cs[k₁.1]'k₁.2).isCycle then (i₁.1 + 1) % (cs[k₁.1]'k₁.2).es.length else i₁.1 + 1) =
          (if (cs[k₁.1]'k₁.2).isCycle then (i₂.1 + 1) % (cs[k₁.1]'k₁.2).es.length else i₂.1 + 1) := by
        have := (List.nodup_iff_injective_getElem.mp (cs[k₁.1]'k₁.2).vs_nodup)
          (a₁ := ⟨_, hbound1⟩) (a₂ := ⟨_, hbound2⟩) hvs_eq
        simpa using this
      have hi : i₁.1 = i₂.1 := by
        cases hcyc : (cs[k₁.1]'k₁.2).isCycle
        · simp [hcyc] at hidx_eq; omega
        · simp only [hcyc, ↓reduceIte] at hidx_eq
          by_cases h1l : i₁.1 + 1 = (cs[k₁.1]'k₁.2).es.length <;>
            by_cases h2l : i₂.1 + 1 = (cs[k₁.1]'k₁.2).es.length
          · omega
          · rw [h1l, Nat.mod_self, Nat.mod_eq_of_lt (by omega : i₂.1 + 1 < (cs[k₁.1]'k₁.2).es.length)] at hidx_eq; omega
          · rw [h2l, Nat.mod_self, Nat.mod_eq_of_lt (by omega : i₁.1 + 1 < (cs[k₁.1]'k₁.2).es.length)] at hidx_eq; omega
          · rw [Nat.mod_eq_of_lt (by omega : i₁.1 + 1 < (cs[k₁.1]'k₁.2).es.length),
                Nat.mod_eq_of_lt (by omega : i₂.1 + 1 < (cs[k₁.1]'k₁.2).es.length)] at hidx_eq; omega
      congr 1

/-- Bundled structural data for a constant odd cycle in `theorem_4_1_directions`. -/
structure ConstOddData {V E C : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [DecidableEq C]
    (G : Multigraph V E) (L : E → Finset C) (N : Finset E)
    (D : DirectedComponent G (Finset.univ \ N)) where
  hc : D.isCycle = true
  hm : 3 ≤ D.es.length
  d : C
  k : Fin D.es.length
  AF : Finset C
  AT : Finset C
  cBase : Fin D.es.length → C
  hd : ∀ i : Fin D.es.length, d ∈ L (D.es[i.1]'i.2) ∧
    d ∉ matchListAt G L N (D.vs[i.1]'(by have := D.len_spec; simp [hc] at this; omega))
  hAF_sub : AF ⊆ (L (D.es[(cycPrev (by omega : 2 ≤ D.es.length) k).1]'(cycPrev _ k).2)).erase d
  hAT_sub : AT ⊆ (L (D.es[k.1]'k.2)).erase d
  hAF_card : AF.card = 2
  hAT_card : AT.card = 2
  hAF_ne_AT : AF ≠ AT
  hcBase_L : ∀ j : Fin D.es.length, j ≠ k → j ≠ cycPrev (by omega : 2 ≤ D.es.length) k → cBase j ∈ L (D.es[j.1]'j.2)
  hcBase_odd : ∀ j : Fin D.es.length, ((j.1 + D.es.length - k.1) % D.es.length) % 2 = 1 → cBase j = d
  hcBase_even : ∀ j : Fin D.es.length, j ≠ k → j ≠ cycPrev (by omega : 2 ≤ D.es.length) k →
    ((j.1 + D.es.length - k.1) % D.es.length) % 2 = 0 → cBase j ≠ d
  hcBase_adj : ∀ j : Fin D.es.length, j ≠ k → j ≠ cycPrev (by omega : 2 ≤ D.es.length) k →
    cycNext (by omega : 2 ≤ D.es.length) j ≠ k →
    cycNext (by omega : 2 ≤ D.es.length) j ≠ cycPrev (by omega : 2 ≤ D.es.length) k →
    cBase j ≠ cBase (cycNext (by omega : 2 ≤ D.es.length) j)

set_option maxHeartbeats 800000 in
/-- Theorem 4.1 (`n:directions`): Let `G` have maximum degree ≤ 3, let `N` be a matching
covering all degree-3 vertices, and orient `F = G - N` by `O`. Suppose every edge list has
size ≥ 3, every degree-2 vertex `v` in `F` has a departure colour in `L(e_v) \ P(v)`, and
every odd cycle of `O` either admits a nonconstant choice of such departure colours or has
two consecutive edges with distinct lists. Then the lists suffice. -/
theorem theorem_4_1_directions (G : Multigraph V E) (L : E → Finset C)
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
          ∃ c₁ ∈ L (D.es[i.1]'i.2) \ matchListAt G L N (D.vs[i.1]'(by have := D.len_spec; simp [hc] at this; omega)),
          ∃ c₂ ∈ L (D.es[j.1]'j.2) \ matchListAt G L N (D.vs[j.1]'(by have := D.len_spec; simp [hc] at this; omega)),
          c₁ ≠ c₂) ∨
        (∃ (hn : 2 ≤ D.es.length) (i : Fin D.es.length),
          L (D.es[i.1]'i.2) ≠ L (D.es[(cycNext hn i).1]'(cycNext hn i).2))) :
    G.ListsSuffice L := by
  classical
  by_cases hEempty : IsEmpty E
  · exact ⟨fun e => hEempty.elim e, fun e => hEempty.elim e, fun _ e => hEempty.elim e⟩
  · rw [not_isEmpty_iff] at hEempty
    obtain ⟨e_arb⟩ := hEempty
    have hpos_arb : 0 < (L e_arb).card := by have := hL e_arb; omega
    haveI : Nonempty C := ⟨Classical.choose (Finset.card_pos.mp hpos_arb)⟩
    let F := Finset.univ \ N
    obtain ⟨cs, hcsO, hcov, hdisj⟩ := oriented_decomp G F O
    -- Predicate: component `idx` is an odd cycle whose departure choices in `L e \ P v` are ALL equal to a single colour `d`!
    let isConstOdd : Fin cs.length → Prop := fun idx =>
      let D := cs[idx.1]'idx.2
      ∃ (hc : D.isCycle = true), D.es.length % 2 = 1 ∧
        ¬ ∃ i j : Fin D.es.length,
          ∃ c₁ ∈ L (D.es[i.1]'i.2) \ matchListAt G L N (D.vs[i.1]'(by have := D.len_spec; simp [hc] at this; omega)),
          ∃ c₂ ∈ L (D.es[j.1]'j.2) \ matchListAt G L N (D.vs[j.1]'(by have := D.len_spec; simp [hc] at this; omega)),
          c₁ ≠ c₂
    -- Extract the structure of each constant odd cycle `idx`:
    -- common colour `d`, distinguished centre `k : Fin m` with `L (es[prev k]) ≠ L (es[k])`,
    -- distinct 2-element arm pairs `A_F ⊆ (L armF).erase d`, `A_T ⊆ (L armT).erase d`,
    -- and a proper precolouring of all non-arm edges of `D` using `d` on the matching missing ONLY `x = vs[k]`!
    have hconstOddData : ∀ idx : Fin cs.length, isConstOdd idx →
        Nonempty (ConstOddData G L N (cs[idx.1]'idx.2)) := by
      intro idx ⟨hc, hoddLen, hnoNonconst⟩
      have hlen : (cs[idx.1]'idx.2).vs.length = (cs[idx.1]'idx.2).es.length ∧ 2 ≤ (cs[idx.1]'idx.2).es.length := by
        have hsp := (cs[idx.1]'idx.2).len_spec; rw [hc] at hsp; simpa using hsp
      have hm3 : 3 ≤ (cs[idx.1]'idx.2).es.length := by omega
      have hm2 : 2 ≤ (cs[idx.1]'idx.2).es.length := hlen.2
      have hvs_eq : (cs[idx.1]'idx.2).vs.length = (cs[idx.1]'idx.2).es.length := hlen.1
      -- Every vertex of `D` has `F`-degree 2!
      have hdeg2D : ∀ i : Fin (cs[idx.1]'idx.2).es.length, G.degreeIn F ((cs[idx.1]'idx.2).vs[i.1]'(by omega)) = 2 := by
        intro i
        have hprev_ne : (cs[idx.1]'idx.2).es[(cycPrev hm2 i).1]'(cycPrev hm2 i).2 ≠ (cs[idx.1]'idx.2).es[i.1]'i.2 := by
          intro heq
          have hinj := (List.nodup_iff_injective_getElem.mp (cs[idx.1]'idx.2).es_nodup) (a₁ := cycPrev hm2 i) (a₂ := i) heq
          have hval := congrArg Fin.val hinj
          simp only [cycPrev] at hval
          by_cases hi0 : i.1 = 0
          · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : (cs[idx.1]'idx.2).es.length - 1 < (cs[idx.1]'idx.2).es.length)] at hval; omega
          · have h1 : i.1 + (cs[idx.1]'idx.2).es.length - 1 = (i.1 - 1) + (cs[idx.1]'idx.2).es.length := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < (cs[idx.1]'idx.2).es.length)] at hval; omega
        have hinc1 : G.Inc ((cs[idx.1]'idx.2).vs[i.1]'(by omega)) ((cs[idx.1]'idx.2).es[(cycPrev hm2 i).1]'(cycPrev hm2 i).2) := by
          rw [(cs[idx.1]'idx.2).inc_iff_endpoints]; right
          simp only [hc, ↓reduceIte]
          have hidx_e : ((cycPrev hm2 i).1 + 1) % (cs[idx.1]'idx.2).es.length = i.1 := congrArg Fin.val (cycNext_prev hm2 i)
          simp only [hidx_e]
        have hinc2 : G.Inc ((cs[idx.1]'idx.2).vs[i.1]'(by omega)) ((cs[idx.1]'idx.2).es[i.1]'i.2) := by
          rw [(cs[idx.1]'idx.2).inc_iff_endpoints]; exact Or.inl rfl
        have hpair_sub : ({(cs[idx.1]'idx.2).es[(cycPrev hm2 i).1]'(cycPrev hm2 i).2, (cs[idx.1]'idx.2).es[i.1]'i.2} : Finset E) ⊆
            G.incEdgesIn F ((cs[idx.1]'idx.2).vs[i.1]'(by omega)) := by
          intro e he; simp at he; rcases he with rfl | rfl
          · exact Multigraph.mem_incEdgesIn.mpr ⟨(cs[idx.1]'idx.2).es_subset _ (List.getElem_mem _), hinc1⟩
          · exact Multigraph.mem_incEdgesIn.mpr ⟨(cs[idx.1]'idx.2).es_subset _ (List.getElem_mem _), hinc2⟩
        have hge2 : 2 ≤ G.degreeIn F ((cs[idx.1]'idx.2).vs[i.1]'(by omega)) := by
          unfold Multigraph.degreeIn
          rw [← Finset.card_pair hprev_ne]
          exact Finset.card_le_card hpair_sub
        have hle2 : G.degreeIn F ((cs[idx.1]'idx.2).vs[i.1]'(by omega)) ≤ 2 :=
          O.deg_le_two ((cs[idx.1]'idx.2).vs[i.1]'(by omega))
        omega
      have hne_dep : ∀ i : Fin (cs[idx.1]'idx.2).es.length,
          (L ((cs[idx.1]'idx.2).es[i.1]'i.2) \ matchListAt G L N ((cs[idx.1]'idx.2).vs[i.1]'(by omega))).Nonempty := by
        intro i
        exact hdep ((cs[idx.1]'idx.2).vs[i.1]'(by omega)) (hdeg2D i) ((cs[idx.1]'idx.2).es[i.1]'i.2)
          ((cs[idx.1]'idx.2).es_subset _ (List.getElem_mem i.2)) (congrArg Prod.fst (hcsO (cs[idx.1]'idx.2) (List.getElem_mem idx.2) i.1 i.2))
      let i0 : Fin (cs[idx.1]'idx.2).es.length := ⟨0, by omega⟩
      obtain ⟨d, hd0⟩ := hne_dep i0
      have hd_all : ∀ i : Fin (cs[idx.1]'idx.2).es.length, d ∈ L ((cs[idx.1]'idx.2).es[i.1]'i.2) ∧ d ∉ matchListAt G L N ((cs[idx.1]'idx.2).vs[i.1]'(by omega)) := by
        intro i
        obtain ⟨c2, hc2⟩ := hne_dep i
        have heq : d = c2 := by
          by_contra hne; exact hnoNonconst ⟨i0, i, d, hd0, c2, hc2, hne⟩
        subst heq; exact Finset.mem_sdiff.mp hc2
      -- By `hodd`, two consecutive edges on `D` have different lists!
      have hdiff_ex : ∃ k : Fin (cs[idx.1]'idx.2).es.length, L ((cs[idx.1]'idx.2).es[(cycPrev hm2 k).1]'(cycPrev hm2 k).2) ≠ L ((cs[idx.1]'idx.2).es[k.1]'k.2) := by
        rcases hodd (cs[idx.1]'idx.2) (hcsO (cs[idx.1]'idx.2) (List.getElem_mem idx.2)) hc hoddLen with hnc | ⟨_, i, hi⟩
        · exact absurd hnc hnoNonconst
        · refine ⟨cycNext hm2 i, ?_⟩
          simpa [cycPrev_next] using hi
      obtain ⟨k, hk_diff⟩ := hdiff_ex
      -- Trim `(L armF).erase d` and `(L armT).erase d` to distinct pairs `AF, AT`!
      have herase_ne : (L ((cs[idx.1]'idx.2).es[(cycPrev hm2 k).1]'(cycPrev hm2 k).2)).erase d ≠ (L ((cs[idx.1]'idx.2).es[k.1]'k.2)).erase d := by
        intro heq
        apply hk_diff
        rw [← Finset.insert_erase (hd_all (cycPrev hm2 k)).1, ← Finset.insert_erase (hd_all k).1, heq]
      have herase_c1 : 2 ≤ ((L ((cs[idx.1]'idx.2).es[(cycPrev hm2 k).1]'(cycPrev hm2 k).2)).erase d).card := by
        have := Finset.card_erase_of_mem (hd_all (cycPrev hm2 k)).1
        have := hL ((cs[idx.1]'idx.2).es[(cycPrev hm2 k).1]'(cycPrev hm2 k).2); omega
      have herase_c2 : 2 ≤ ((L ((cs[idx.1]'idx.2).es[k.1]'k.2)).erase d).card := by
        have := Finset.card_erase_of_mem (hd_all k).1
        have := hL ((cs[idx.1]'idx.2).es[k.1]'k.2); omega
      obtain ⟨AF, AT, hAFsub, hATsub, hAF2, hAT2, hAFneAT⟩ :=
        trim_distinct_pairs herase_c1 herase_c2 herase_ne
      -- Precolouring `cBase`: `d` at odd clockwise distance from `k`, arbitrary non-`d` at even distance!
      have halt_j : ∀ j : Fin (cs[idx.1]'idx.2).es.length, ((L ((cs[idx.1]'idx.2).es[j.1]'j.2)).erase d).Nonempty := fun j =>
        Finset.card_pos.mp (by have := Finset.card_erase_of_mem (hd_all j).1; have := hL ((cs[idx.1]'idx.2).es[j.1]'j.2); omega)
      let cBase : Fin (cs[idx.1]'idx.2).es.length → C := fun j =>
        if ((j.1 + (cs[idx.1]'idx.2).es.length - k.1) % (cs[idx.1]'idx.2).es.length) % 2 = 1 then d else Classical.choose (halt_j j)
      refine ⟨⟨hc, hm3, d, k, AF, AT, cBase, hd_all, hAFsub, hATsub, hAF2, hAT2, hAFneAT, ?_, ?_, ?_, ?_⟩⟩
      · intro j _ _
        simp only [cBase]; split_ifs
        · exact (hd_all j).1
        · exact (Finset.mem_erase.mp (Classical.choose_spec (halt_j j))).2
      · intro j hpar; simp [cBase, hpar]
      · intro j _ _ hpar
        dsimp only [cBase]
        rw [ite_eq_right (fun h => by omega)]
        exact (Finset.mem_erase.mp (Classical.choose_spec (halt_j j))).1
      · intro j hjk hjprev hnjk hnjprev
        let dj := (j.1 + (cs[idx.1]'idx.2).es.length - k.1) % (cs[idx.1]'idx.2).es.length
        let dnj := ((cycNext hm2 j).1 + (cs[idx.1]'idx.2).es.length - k.1) % (cs[idx.1]'idx.2).es.length
        have hdj_ne0 : dj ≠ 0 := by
          intro h0; apply hjk; ext
          have h1 : (j.1 + (cs[idx.1]'idx.2).es.length - k.1) % (cs[idx.1]'idx.2).es.length = 0 := h0
          by_cases hjk_le : k.1 ≤ j.1
          · have h2 : j.1 + (cs[idx.1]'idx.2).es.length - k.1 = (j.1 - k.1) + (cs[idx.1]'idx.2).es.length := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.1 - k.1 < (cs[idx.1]'idx.2).es.length)] at h1; omega
          · rw [Nat.mod_eq_of_lt (by omega : j.1 + (cs[idx.1]'idx.2).es.length - k.1 < (cs[idx.1]'idx.2).es.length)] at h1; omega
        have hdj_nelast : dj ≠ (cs[idx.1]'idx.2).es.length - 1 := by
          intro hlast; apply hjprev; ext
          simp only [cycPrev]
          have h1 : (j.1 + (cs[idx.1]'idx.2).es.length - k.1) % (cs[idx.1]'idx.2).es.length = (cs[idx.1]'idx.2).es.length - 1 := hlast
          by_cases hjk_le : k.1 ≤ j.1
          · have h2 : j.1 + (cs[idx.1]'idx.2).es.length - k.1 = (j.1 - k.1) + (cs[idx.1]'idx.2).es.length := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.1 - k.1 < (cs[idx.1]'idx.2).es.length)] at h1
            by_cases hk0 : k.1 = 0
            · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : (cs[idx.1]'idx.2).es.length - 1 < (cs[idx.1]'idx.2).es.length)]; omega
            · have h3 : k.1 + (cs[idx.1]'idx.2).es.length - 1 = (k.1 - 1) + (cs[idx.1]'idx.2).es.length := by omega
              rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.1 - 1 < (cs[idx.1]'idx.2).es.length)]; omega
          · rw [Nat.mod_eq_of_lt (by omega : j.1 + (cs[idx.1]'idx.2).es.length - k.1 < (cs[idx.1]'idx.2).es.length)] at h1
            have h3 : k.1 + (cs[idx.1]'idx.2).es.length - 1 = (k.1 - 1) + (cs[idx.1]'idx.2).es.length := by omega
            rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.1 - 1 < (cs[idx.1]'idx.2).es.length)]; omega
        have hdnj_eq : dnj = dj + 1 := by
          have hmod : dnj = (dj + 1) % (cs[idx.1]'idx.2).es.length := by
            simp only [dnj, dj, cycNext]
            have h1 : (j.1 + 1) % (cs[idx.1]'idx.2).es.length + (cs[idx.1]'idx.2).es.length - k.1 =
                (j.1 + 1) % (cs[idx.1]'idx.2).es.length + ((cs[idx.1]'idx.2).es.length - k.1) := by omega
            have h2 : (j.1 + 1) % (cs[idx.1]'idx.2).es.length + ((cs[idx.1]'idx.2).es.length - k.1) ≡
                (j.1 + 1) + ((cs[idx.1]'idx.2).es.length - k.1) [MOD (cs[idx.1]'idx.2).es.length] :=
              Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
            have h3 : (j.1 + 1) + ((cs[idx.1]'idx.2).es.length - k.1) = (j.1 + (cs[idx.1]'idx.2).es.length - k.1) + 1 := by omega
            have h4 : (j.1 + (cs[idx.1]'idx.2).es.length - k.1) + 1 ≡
                (j.1 + (cs[idx.1]'idx.2).es.length - k.1) % (cs[idx.1]'idx.2).es.length + 1 [MOD (cs[idx.1]'idx.2).es.length] :=
              Nat.ModEq.add_right 1 (Nat.mod_modEq _ _).symm
            rw [h1]; exact h2.trans (by rw [h3]; exact h4)
          have hdj_lt : dj < (cs[idx.1]'idx.2).es.length := Nat.mod_lt _ (by omega)
          rw [hmod, Nat.mod_eq_of_lt (by omega)]
        simp only [cBase]
        change (if dj % 2 = 1 then d else Classical.choose (halt_j j)) ≠
               (if dnj % 2 = 1 then d else Classical.choose (halt_j (cycNext hm2 j)))
        rw [hdnj_eq]
        by_cases hp : dj % 2 = 1
        · have hp1 : (dj + 1) % 2 ≠ 1 := by omega
          simp only [hp, hp1, ↓reduceIte]
          exact (Finset.mem_erase.mp (Classical.choose_spec (halt_j (cycNext hm2 j)))).1.symm
        · have hp1 : (dj + 1) % 2 = 1 := by omega
          simp only [hp, hp1, ↓reduceIte]
          exact (Finset.mem_erase.mp (Classical.choose_spec (halt_j j))).1
    -- For every good component (`¬ isConstOdd idx`), pick a valid colouring via `path_runs_exists`/`cycle_runs_exists`!
    -- For every constant odd cycle whose centre `x_idx` has NO matching edge in `N`, colour its two arms immediately!
    -- For the remaining constant odd cycles (whose centre `x_idx` HAS a matching edge in `N`), form the star set `S`
    -- and solve all stars via `color_star_digraph`!
    -- Let's package the per-component pre-star data cleanly:
    let oddData : ∀ idx, isConstOdd idx → ConstOddData G L N (cs[idx.1]'idx.2) :=
      fun idx h => Classical.choice (hconstOddData idx h)
    let dOf : ∀ idx, isConstOdd idx → C := fun idx h => (oddData idx h).d
    let kOf : ∀ idx (h : isConstOdd idx), Fin (cs[idx.1]'idx.2).es.length := fun idx h => (oddData idx h).k
    let centreOf : ∀ idx, isConstOdd idx → V := fun idx h =>
      let D := cs[idx.1]'idx.2
      have hc : D.isCycle = true := (oddData idx h).hc
      D.vs[(kOf idx h).1]'(by have hsp := D.len_spec; rw [hc] at hsp; simp at hsp; exact (kOf idx h).2.trans_eq hsp.1.symm)
    let armEdgeOf : ∀ idx, isConstOdd idx → Bool → E := fun idx h b =>
      let D := cs[idx.1]'idx.2
      have hm : 3 ≤ D.es.length := (oddData idx h).hm
      if b then D.es[(kOf idx h).1]'(kOf idx h).2
      else D.es[(cycPrev (by omega : 2 ≤ D.es.length) (kOf idx h)).1]'(cycPrev _ (kOf idx h)).2
    let armFarOf : ∀ idx, isConstOdd idx → Bool → V := fun idx h b =>
      let D := cs[idx.1]'idx.2
      have hc : D.isCycle = true := (oddData idx h).hc
      have hm : 3 ≤ D.es.length := (oddData idx h).hm
      if b then D.vs[(cycNext (by omega : 2 ≤ D.es.length) (kOf idx h)).1]'(by
        have hsp := D.len_spec; rw [hc] at hsp; simp at hsp; rw [hsp.1]; exact (cycNext _ _).2)
      else D.vs[(cycPrev (by omega : 2 ≤ D.es.length) (kOf idx h)).1]'(by
        have hsp := D.len_spec; rw [hc] at hsp; simp at hsp; rw [hsp.1]; exact (cycPrev _ _).2)
    let armPairOf : ∀ idx, isConstOdd idx → Bool → Finset C := fun idx h b =>
      if b then (oddData idx h).AT else (oddData idx h).AF
    -- Star set `S ⊆ Fin cs.length`: constant odd cycles whose centre meets `N`!
    let S : Finset (Fin cs.length) := Finset.univ.filter (fun idx =>
      ∃ h : isConstOdd idx, ∃ m ∈ N, G.Inc (centreOf idx h) m)
    -- Step 1: Colour all non-star-arm edges of `F`!
    -- For every `idx : Fin cs.length`:
    -- - if `¬ isConstOdd idx`, colour all edges of `cs[idx]` using `path_runs_exists`/`cycle_runs_exists`
    --   such that every deg-2 vertex `v` of `F` sees a colour outside `matchListAt G L N v`;
    -- - if `h : isConstOdd idx`, use `cBase` on non-arm edges, and if `idx ∉ S` (no matching edge at centre),
    --   pick distinct colours in `AF, AT` on the two arms!
    have hpreF_comp : ∀ idx : Fin cs.length,
        ∃ cD : Fin (cs[idx.1]'idx.2).es.length → C,
          (∀ j, cD j ∈ L ((cs[idx.1]'idx.2).es[j.1]'j.2)) ∧
          ((cs[idx.1]'idx.2).isCycle = false → ∀ i (hi : i + 1 < (cs[idx.1]'idx.2).es.length),
            cD ⟨i, by omega⟩ ≠ cD ⟨i + 1, hi⟩) ∧
          ((cs[idx.1]'idx.2).isCycle = true → ∀ (hn : 2 ≤ (cs[idx.1]'idx.2).es.length) (i : Fin (cs[idx.1]'idx.2).es.length),
            (idx ∉ S → cD i ≠ cD (cycNext hn i)) ∧
            (∀ (h : isConstOdd idx),
              (i ≠ kOf idx h → i ≠ cycPrev hn (kOf idx h) →
                cycNext hn i ≠ kOf idx h → cycNext hn i ≠ cycPrev hn (kOf idx h) →
                cD i ≠ cD (cycNext hn i)) ∧
              (((i.1 + (cs[idx.1]'idx.2).es.length - (kOf idx h).1) % (cs[idx.1]'idx.2).es.length) % 2 = 1 →
                cD i = dOf idx h))) ∧
          (¬ isConstOdd idx → ∀ v ∈ (cs[idx.1]'idx.2).vs, G.degreeIn F v = 2 →
            ∃ j : Fin (cs[idx.1]'idx.2).es.length,
              G.Inc v ((cs[idx.1]'idx.2).es[j.1]'j.2) ∧ cD j ∉ matchListAt G L N v) := by
      intro idx
      let D := cs[idx.1]'idx.2
      by_cases hco : isConstOdd idx
      · -- Constant odd cycle!
        let od := oddData idx hco
        have hc : D.isCycle = true := od.hc
        have hm3 : 3 ≤ D.es.length := od.hm
        have hm2 : 2 ≤ D.es.length := by omega
        let AF := od.AF
        let AT := od.AT
        let cBase := od.cBase
        have hAF2 : AF.card = 2 := od.hAF_card
        have hAT2 : AT.card = 2 := od.hAT_card
        -- Pick distinct colours `aF ∈ AF`, `aT ∈ AT` (for the `idx ∉ S` case, or dummy for `idx ∈ S`, overwritten later).
        obtain ⟨aF, haF⟩ := Finset.card_pos.mp (by omega : 0 < AF.card)
        have hATpos : 0 < (AT.erase aF).card := by
          have := Finset.pred_card_le_card_erase (s := AT) (a := aF); omega
        obtain ⟨aT, haT⟩ := Finset.card_pos.mp hATpos
        rw [Finset.mem_erase] at haT
        have haF_mem : aF ∈ (L (D.es[(cycPrev hm2 (kOf idx hco)).1]'(cycPrev hm2 (kOf idx hco)).2)).erase (dOf idx hco) :=
          od.hAF_sub haF
        have haT_mem : aT ∈ (L (D.es[(kOf idx hco).1]'(kOf idx hco).2)).erase (dOf idx hco) :=
          od.hAT_sub haT.2
        let cD : Fin D.es.length → C := fun j =>
          if j = kOf idx hco then aT
          else if j = cycPrev hm2 (kOf idx hco) then aF
          else cBase j
        have hk_ne_prev : kOf idx hco ≠ cycPrev hm2 (kOf idx hco) := by
          intro heq
          have hval := congrArg Fin.val heq
          simp only [cycPrev] at hval
          have hklt : (kOf idx hco).1 < D.es.length := (kOf idx hco).2
          by_cases hk0 : (kOf idx hco).1 = 0
          · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : D.es.length - 1 < D.es.length)] at hval; omega
          · have h1 : (kOf idx hco).1 + D.es.length - 1 = ((kOf idx hco).1 - 1) + D.es.length := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (kOf idx hco).1 - 1 < D.es.length)] at hval; omega
        refine ⟨cD, ?_, fun h => by rw [hc] at h; simp at h, ?_, fun h => absurd hco h⟩
        · intro j; simp only [cD]
          split_ifs with h1 h2
          · subst h1; exact (Finset.mem_erase.mp haT_mem).2
          · subst h2; exact (Finset.mem_erase.mp haF_mem).2
          · exact od.hcBase_L j h1 h2
        · intro _ hn i
          have hklt : (kOf idx hco).1 < D.es.length := (kOf idx hco).2
          have hd_odd : ∀ j : Fin D.es.length,
              ((j.1 + D.es.length - (kOf idx hco).1) % D.es.length) % 2 = 1 →
              j ≠ kOf idx hco ∧ j ≠ cycPrev hn (kOf idx hco) := by
            intro j hpar
            constructor
            · intro hj; subst hj
              have : ((kOf idx hco).1 + D.es.length - (kOf idx hco).1) % D.es.length = 0 := by
                have h1 : (kOf idx hco).1 + D.es.length - (kOf idx hco).1 = D.es.length := by omega
                rw [h1, Nat.mod_self]
              rw [this] at hpar; simp at hpar
            · intro hj; subst hj
              have hoddL : D.es.length % 2 = 1 := hco.2.1
              have hdist : ((cycPrev hn (kOf idx hco)).1 + D.es.length - (kOf idx hco).1) % D.es.length = D.es.length - 1 := by
                simp only [cycPrev]
                by_cases hk0 : (kOf idx hco).1 = 0
                · rw [hk0, Nat.zero_add, Nat.sub_zero, Nat.mod_eq_of_lt (by omega : D.es.length - 1 < D.es.length)]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : D.es.length - 1 < D.es.length)]
                · have h1 : (kOf idx hco).1 + D.es.length - 1 = ((kOf idx hco).1 - 1) + D.es.length := by omega
                  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (kOf idx hco).1 - 1 < D.es.length)]
                  rw [Nat.mod_eq_of_lt (by omega : (kOf idx hco).1 - 1 + D.es.length - (kOf idx hco).1 < D.es.length)]
                  omega
              rw [hdist] at hpar; omega
          refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩
          · intro _
            have hilt : i.1 < D.es.length := i.2
            by_cases h1 : i = kOf idx hco
            · subst h1
              have hnxt_odd : (((cycNext hn (kOf idx hco)).1 + D.es.length - (kOf idx hco).1) % D.es.length) % 2 = 1 := by
                have hdist : ((cycNext hn (kOf idx hco)).1 + D.es.length - (kOf idx hco).1) % D.es.length = 1 := by
                  simp only [cycNext]
                  by_cases hl : (kOf idx hco).1 + 1 = D.es.length
                  · rw [hl, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : D.es.length - (kOf idx hco).1 < D.es.length)]; omega
                  · rw [Nat.mod_eq_of_lt (by omega : (kOf idx hco).1 + 1 < D.es.length)]
                    have : (kOf idx hco).1 + 1 + D.es.length - (kOf idx hco).1 = 1 + D.es.length := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < D.es.length)]
                rw [hdist]
              have ⟨hn1, hn2⟩ := hd_odd (cycNext hn (kOf idx hco)) hnxt_odd
              simp only [cD, ↓reduceIte, hn1, hn2]
              have hcb : cBase (cycNext hn (kOf idx hco)) = dOf idx hco := od.hcBase_odd _ hnxt_odd
              rw [hcb]
              exact (Finset.mem_erase.mp haT_mem).1
            · by_cases h2 : i = cycPrev hn (kOf idx hco)
              · subst h2
                rw [cycNext_prev]
                simp only [cD, hk_ne_prev.symm, ↓reduceIte]
                exact haT.1.symm
              · by_cases h3 : cycNext hn i = kOf idx hco
                · exfalso; apply h2
                  have := congrArg (cycPrev hn) h3; rwa [cycPrev_next] at this
                · by_cases h4 : cycNext hn i = cycPrev hn (kOf idx hco)
                  · have hoddL : D.es.length % 2 = 1 := hco.2.1
                    have hi_odd : ((i.1 + D.es.length - (kOf idx hco).1) % D.es.length) % 2 = 1 := by
                      have hdist : (i.1 + D.es.length - (kOf idx hco).1) % D.es.length = D.es.length - 2 := by
                        have hnext_d : ((cycNext hn i).1 + D.es.length - (kOf idx hco).1) % D.es.length = D.es.length - 1 := by
                          rw [h4]; simp only [cycPrev]
                          by_cases hk0 : (kOf idx hco).1 = 0
                          · rw [hk0, Nat.zero_add, Nat.sub_zero, Nat.mod_eq_of_lt (by omega : D.es.length - 1 < D.es.length)]
                            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : D.es.length - 1 < D.es.length)]
                          · have ha1 : (kOf idx hco).1 + D.es.length - 1 = ((kOf idx hco).1 - 1) + D.es.length := by omega
                            rw [ha1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (kOf idx hco).1 - 1 < D.es.length)]
                            rw [Nat.mod_eq_of_lt (by omega : (kOf idx hco).1 - 1 + D.es.length - (kOf idx hco).1 < D.es.length)]; omega
                        have hmod : ((cycNext hn i).1 + D.es.length - (kOf idx hco).1) % D.es.length =
                            ((i.1 + D.es.length - (kOf idx hco).1) % D.es.length + 1) % D.es.length := by
                          simp only [cycNext]
                          have ha1 : (i.1 + 1) % D.es.length + D.es.length - (kOf idx hco).1 =
                              (i.1 + 1) % D.es.length + (D.es.length - (kOf idx hco).1) := by omega
                          have ha2 : (i.1 + 1) % D.es.length + (D.es.length - (kOf idx hco).1) ≡
                              (i.1 + 1) + (D.es.length - (kOf idx hco).1) [MOD D.es.length] :=
                            Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
                          have ha3 : (i.1 + 1) + (D.es.length - (kOf idx hco).1) = (i.1 + D.es.length - (kOf idx hco).1) + 1 := by omega
                          have ha4 : (i.1 + D.es.length - (kOf idx hco).1) + 1 ≡
                              (i.1 + D.es.length - (kOf idx hco).1) % D.es.length + 1 [MOD D.es.length] :=
                            Nat.ModEq.add_right 1 (Nat.mod_modEq _ _).symm
                          rw [ha1]; exact ha2.trans (by rw [ha3]; exact ha4)
                        rw [hmod] at hnext_d
                        have hlt := Nat.mod_lt (i.1 + D.es.length - (kOf idx hco).1) (by omega : 0 < D.es.length)
                        by_cases htop : (i.1 + D.es.length - (kOf idx hco).1) % D.es.length + 1 = D.es.length
                        · rw [htop, Nat.mod_self] at hnext_d; omega
                        · rw [Nat.mod_eq_of_lt (by omega : (i.1 + D.es.length - (kOf idx hco).1) % D.es.length + 1 < D.es.length)] at hnext_d; omega
                      rw [hdist]; omega
                    simp only [cD, h1, h2, h4, ↓reduceIte, hk_ne_prev.symm]
                    have hcb : cBase i = dOf idx hco := od.hcBase_odd i hi_odd
                    rw [hcb]
                    exact (Finset.mem_erase.mp haF_mem).1.symm
                  · simp only [cD, h1, h2, h3, h4, ↓reduceIte]
                    exact od.hcBase_adj i h1 h2 h3 h4
          · intro h1 h2 h3 h4
            simp only [cD, h1, h2, h3, h4, ↓reduceIte]
            exact od.hcBase_adj i h1 h2 h3 h4
          · intro hpar
            have ⟨h1, h2⟩ := hd_odd i hpar
            simp only [cD, h1, h2, ↓reduceIte]
            exact od.hcBase_odd i hpar
      · -- Good component (`¬ isConstOdd idx`): path, even cycle, or odd cycle with nonconstant choices!
        have hreq_ex : ∃ req : Fin D.es.length → C,
            (∀ i, req i ∈ L (D.es[i.1]'i.2)) ∧
            (∀ i : Fin D.es.length,
              let v := D.vs[i.1]'(by cases hc : D.isCycle <;> have := D.len_spec <;> simp [hc] at this ⊢ <;> omega)
              G.degreeIn F v = 2 → req i ∉ matchListAt G L N v) ∧
            (D.isCycle = true → D.es.length % 2 = 0 ∨ ∃ i j, req i ≠ req j) := by
          have hpick : ∀ i : Fin D.es.length, ∃ c ∈ L (D.es[i.1]'i.2),
              let v := D.vs[i.1]'(by cases hc : D.isCycle <;> have := D.len_spec <;> simp [hc] at this ⊢ <;> omega)
              G.degreeIn F v = 2 → c ∉ matchListAt G L N v := by
            intro i
            let v := D.vs[i.1]'(by cases hc : D.isCycle <;> have := D.len_spec <;> simp [hc] at this ⊢ <;> omega)
            by_cases hd2 : G.degreeIn F v = 2
            · obtain ⟨c, hc⟩ := hdep v hd2 (D.es[i.1]'i.2) (D.es_subset _ (List.getElem_mem i.2))
                (congrArg Prod.fst (hcsO D (List.getElem_mem idx.2) i.1 i.2))
              rw [Finset.mem_sdiff] at hc
              exact ⟨c, hc.1, fun _ => hc.2⟩
            · obtain ⟨c, hc⟩ := Finset.card_pos.mp (by have := hL (D.es[i.1]'i.2); omega : 0 < (L (D.es[i.1]'i.2)).card)
              exact ⟨c, hc, fun h => absurd h hd2⟩
          by_cases hcyc : D.isCycle = true
          · by_cases hev : D.es.length % 2 = 0
            · exact ⟨fun i => Classical.choose (hpick i), fun i => (Classical.choose_spec (hpick i)).1,
                fun i => (Classical.choose_spec (hpick i)).2, fun _ => Or.inl hev⟩
            · have hoddL : D.es.length % 2 = 1 := by omega
              have hnc : ∃ i j : Fin D.es.length,
                  ∃ c₁ ∈ L (D.es[i.1]'i.2) \ matchListAt G L N (D.vs[i.1]'(by have := D.len_spec; simp [hcyc] at this; omega)),
                  ∃ c₂ ∈ L (D.es[j.1]'j.2) \ matchListAt G L N (D.vs[j.1]'(by have := D.len_spec; simp [hcyc] at this; omega)),
                  c₁ ≠ c₂ := by
                by_contra hno; exact hco ⟨hcyc, hoddL, hno⟩
              obtain ⟨i₁, i₂, c₁, hc₁, c₂, hc₂, hc12⟩ := hnc
              rw [Finset.mem_sdiff] at hc₁ hc₂
              have hm2 : 2 ≤ D.es.length := by have := D.len_spec; simp [hcyc] at this; exact this.2
              by_cases hi12 : i₁ = i₂
              · subst hi12
                let j : Fin D.es.length := cycNext hm2 i₁
                have hji : j ≠ i₁ := by
                  intro h; have hv := congrArg Fin.val h; simp only [j, cycNext] at hv
                  by_cases hl : i₁.1 + 1 = D.es.length
                  · rw [hl, Nat.mod_self] at hv; omega
                  · rw [Nat.mod_eq_of_lt (by omega : i₁.1 + 1 < D.es.length)] at hv; omega
                let c_pick := if Classical.choose (hpick j) = c₁ then c₂ else c₁
                let req : Fin D.es.length → C := fun i => if i = i₁ then c_pick else Classical.choose (hpick i)
                refine ⟨req, ?_, ?_, fun _ => Or.inr ⟨i₁, j, ?_⟩⟩
                · intro i; dsimp only [req]; split_ifs with hi
                  · subst hi
                    by_cases hcp : Classical.choose (hpick j) = c₁
                    · simp only [c_pick, hcp, ↓reduceIte]; exact hc₂.1
                    · simp only [c_pick, hcp, ↓reduceIte]; exact hc₁.1
                  · exact (Classical.choose_spec (hpick i)).1
                · intro i; dsimp only; intro hdeg
                  by_cases hi : i = i₁
                  · subst hi
                    by_cases hcp : Classical.choose (hpick j) = c₁
                    · simp only [req, c_pick, hcp, ↓reduceIte]; exact hc₂.2
                    · simp only [req, c_pick, hcp, ↓reduceIte]; exact hc₁.2
                  · simp only [req, hi, ↓reduceIte]; exact (Classical.choose_spec (hpick i)).2 hdeg
                · dsimp only [req, c_pick]
                  simp only [↓reduceIte, hji]
                  by_cases heq : Classical.choose (hpick j) = c₁
                  · simp only [heq, ↓reduceIte]; exact hc12.symm
                  · simp only [heq, ↓reduceIte]; exact Ne.symm heq
              · let req : Fin D.es.length → C := fun i =>
                  if i = i₁ then c₁ else if i = i₂ then c₂ else Classical.choose (hpick i)
                refine ⟨req, ?_, ?_, fun _ => Or.inr ⟨i₁, i₂, ?_⟩⟩
                · intro i; dsimp only [req]; split_ifs with h1 h2
                  · subst h1; exact hc₁.1
                  · subst h2; exact hc₂.1
                  · exact (Classical.choose_spec (hpick i)).1
                · intro i; dsimp only; intro hdeg
                  by_cases h1 : i = i₁
                  · subst h1; simp only [req, ↓reduceIte]; exact hc₁.2
                  · by_cases h2 : i = i₂
                    · subst h2; simp only [req, h1, ↓reduceIte]; exact hc₂.2
                    · simp only [req, h1, h2, ↓reduceIte]; exact (Classical.choose_spec (hpick i)).2 hdeg
                · simp [req, Ne.symm hi12, hc12]
          · have hcycf : D.isCycle = false := by cases h : D.isCycle <;> simp_all
            exact ⟨fun i => Classical.choose (hpick i), fun i => (Classical.choose_spec (hpick i)).1,
              fun i => (Classical.choose_spec (hpick i)).2, fun h => by simp [hcycf] at h⟩
        obtain ⟨req, hreqL, hreqOut, hreqOdd⟩ := hreq_ex
        by_cases hcyc : D.isCycle = true
        · have hm2 : 2 ≤ D.es.length := by have := D.len_spec; simp [hcyc] at this; exact this.2
          obtain ⟨cD, hcL, hcP, hcR⟩ := cycle_runs_exists D.es.length hm2
            (fun i => L (D.es[i.1]'i.2)) req
            (fun i => hL _) hreqL (hreqOdd hcyc)
          refine ⟨cD, hcL, fun h => by rw [hcyc] at h; simp at h,
            fun _ _ i => ⟨fun _ => hcP i, fun h => absurd h hco⟩, ?_⟩
          intro _ v hv hdeg2
          obtain ⟨i, hveq, _⟩ := D.deg_two_at_index v hv hdeg2
          have hout : req i ∉ matchListAt G L N v := hveq ▸ hreqOut i (hveq ▸ hdeg2)
          rcases hcR i with hprev | hcur
          · refine ⟨cycPrev hm2 i, ?_, by rwa [hprev]⟩
            rw [hveq, D.inc_iff_endpoints]; right; simp only [hcyc, ↓reduceIte]
            have hnext : ((cycPrev hm2 i).1 + 1) % D.es.length = i.1 := congrArg Fin.val (cycNext_prev hm2 i)
            simp only [hnext]
          · refine ⟨i, ?_, by rwa [hcur]⟩
            rw [hveq, D.inc_iff_endpoints]; exact Or.inl rfl
        · have hcycf : D.isCycle = false := by cases h : D.isCycle <;> simp_all
          obtain ⟨cD, hcL, hcP, _, hcR⟩ := path_runs_exists D.es.length
            (fun i => L (D.es[i.1]'i.2)) req
            (fun i => le_trans (by decide : 2 ≤ 3) (hL _)) hreqL
          refine ⟨cD, hcL, fun _ => hcP, fun h => by rw [hcycf] at h; simp at h, ?_⟩
          intro _ v hv hdeg2
          obtain ⟨i, hveq, hposf⟩ := D.deg_two_at_index v hv hdeg2
          have hpos : 0 < i.1 := hposf hcycf
          have hilt : i.1 < D.es.length := i.2
          have hout : req i ∉ matchListAt G L N v := hveq ▸ hreqOut i (hveq ▸ hdeg2)
          have h1 := hcR (i.1 - 1) (by omega)
          have hfin : (⟨i.1 - 1 + 1, by omega⟩ : Fin D.es.length) = i := Fin.ext (by dsimp; omega)
          rw [hfin] at h1
          rcases h1 with hprev | hcur
          · have hilt' : i.1 < (cs[idx.1]'idx.2).es.length := i.2
            refine ⟨⟨i.1 - 1, by omega⟩, ?_, by rwa [hprev]⟩
            rw [hveq, D.inc_iff_endpoints]; right; simp only [hcycf, Bool.false_eq_true, ↓reduceIte]
            have hidx_eq : i.1 - 1 + 1 = i.1 := by omega
            simp only [hidx_eq]
          · refine ⟨i, ?_, by rwa [hcur]⟩
            rw [hveq, D.inc_iff_endpoints]; exact Or.inl rfl
    -- Step 2: Assemble `cBaseF : E → C` from `hpreF_comp`, then set up `color_star_digraph` on `S`!
    -- Helper: unique component index for every edge `e ∈ F` and every vertex `v` in some `cs[idx].vs`.
    have huniq_e : ∀ k₁ k₂ (hk₁ : k₁ < cs.length) (hk₂ : k₂ < cs.length) (e : E),
        e ∈ (cs[k₁]'hk₁).es → e ∈ (cs[k₂]'hk₂).es → k₁ = k₂ := by
      intro k₁ k₂ hk₁ hk₂ e he₁ he₂
      by_contra hne
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem he₁
      have hbound : i₁ < (cs[k₁]'hk₁).vs.length := by
        cases hc : (cs[k₁]'hk₁).isCycle <;> have := (cs[k₁]'hk₁).len_spec <;> simp [hc] at this ⊢ <;> omega
      have hinc1 : G.Inc ((cs[k₁]'hk₁).vs[i₁]'hbound) ((cs[k₁]'hk₁).es[i₁]'hi₁) := by
        rw [(cs[k₁]'hk₁).inc_iff_endpoints]; exact Or.inl rfl
      obtain ⟨i₂, hi₂, heq⟩ := List.getElem_of_mem he₂
      have hinc2 : G.Inc ((cs[k₁]'hk₁).vs[i₁]'hbound) ((cs[k₂]'hk₂).es[i₂]'hi₂) := by rw [heq]; exact hinc1
      rw [(cs[k₂]'hk₂).inc_iff_endpoints] at hinc2
      have hv₂ : (cs[k₁]'hk₁).vs[i₁]'hbound ∈ (cs[k₂]'hk₂).vs := by
        rcases hinc2 with h | h <;> rw [h] <;> exact List.getElem_mem _
      exact hdisj k₁ k₂ hk₁ hk₂ hne _ (List.getElem_mem hbound) hv₂
    have hloc_e : ∀ e ∈ F, ∃ (k : Fin cs.length) (i : Fin (cs[k.1]'k.2).es.length),
        (cs[k.1]'k.2).es[i.1]'i.2 = e := by
      intro e he
      obtain ⟨D, hD, heD⟩ := hcov e he
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hD
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem heD
      exact ⟨⟨k, hk⟩, ⟨i, hi⟩, heq⟩
    obtain ⟨cBaseF, hcBaseF_at⟩ : ∃ cBaseF : E → C,
        ∀ (k : Fin cs.length) (i : Fin (cs[k.1]'k.2).es.length),
          cBaseF ((cs[k.1]'k.2).es[i.1]'i.2) = Classical.choose (hpreF_comp k) i := by
      refine ⟨fun e =>
        if h : e ∈ F then
          let k := Classical.choose (hloc_e e h)
          let i := Classical.choose (Classical.choose_spec (hloc_e e h))
          Classical.choose (hpreF_comp k) i
        else Classical.arbitrary C, ?_⟩
      intro k i
      have heF : (cs[k.1]'k.2).es[i.1]'i.2 ∈ F := (cs[k.1]'k.2).es_subset _ (List.getElem_mem _)
      simp only [dite_eq_left heF]
      have hspec := Classical.choose_spec (Classical.choose_spec (hloc_e _ heF))
      have hfun : ∀ (k₁ k₂ : Fin cs.length) (i₁ : Fin (cs[k₁.1]'k₁.2).es.length)
          (i₂ : Fin (cs[k₂.1]'k₂.2).es.length),
          (cs[k₁.1]'k₁.2).es[i₁.1]'i₁.2 = (cs[k₂.1]'k₂.2).es[i₂.1]'i₂.2 →
          Classical.choose (hpreF_comp k₁) i₁ = Classical.choose (hpreF_comp k₂) i₂ := by
        intro k₁ k₂ i₁ i₂ hs
        have hk : k₁ = k₂ := Fin.ext (huniq_e k₁.1 k₂.1 k₁.2 k₂.2 _
          (by rw [← hs]; exact List.getElem_mem _) (List.getElem_mem _))
        subst hk
        have hi : i₁ = i₂ := (List.nodup_iff_injective_getElem.mp (cs[k₁.1]'k₁.2).es_nodup) (a₁ := i₁) (a₂ := i₂) hs
        subst hi; rfl
      exact hfun _ k _ i hspec
    -- For every star `idx ∈ S`, extract its unique matching edge `mOf idx` and far endpoint `otherOf idx`!
    have hS_co : ∀ idx ∈ S, isConstOdd idx := fun idx h => (Finset.mem_filter.mp h).2.1
    have hS_m : ∀ idx (h : idx ∈ S), ∃ m ∈ N, G.Inc (centreOf idx (hS_co idx h)) m := fun idx h =>
      (Finset.mem_filter.mp h).2.2
    let mOf : ∀ idx ∈ S, E := fun idx h => Classical.choose (hS_m idx h)
    have hmOf_mem : ∀ idx h, mOf idx h ∈ N := fun idx h => (Classical.choose_spec (hS_m idx h)).1
    have hmOf_inc : ∀ idx h, G.Inc (centreOf idx (hS_co idx h)) (mOf idx h) := fun idx h =>
      (Classical.choose_spec (hS_m idx h)).2
    let otherOf : ∀ idx ∈ S, V := fun idx h => G.otherEnd (hmOf_inc idx h)
    -- Every non-centre vertex `w` on any constant odd cycle `idx` is incident to a `dOf`-coloured `F`-edge!
    have hnoncentre_d : ∀ (idx : Fin cs.length) (hco : isConstOdd idx) (v : V),
        v ∈ (cs[idx.1]'idx.2).vs → v ≠ centreOf idx hco →
        ∃ e ∈ F, G.Inc v e ∧ cBaseF e = dOf idx hco ∧ dOf idx hco ∉ matchListAt G L N v ∧
          (∀ b : Bool, e ≠ armEdgeOf idx hco b) := by
      intro idx hco v hv hne_c
      let D := cs[idx.1]'idx.2
      have hc : D.isCycle = true := (oddData idx hco).hc
      have hm3 : 3 ≤ D.es.length := (oddData idx hco).hm
      have hm2 : 2 ≤ D.es.length := by omega
      have hlen : D.vs.length = D.es.length ∧ 2 ≤ D.es.length := by
        have hsp := D.len_spec; rw [hc] at hsp; simpa using hsp
      have hvs_eq : D.vs.length = D.es.length := hlen.1
      have hklt : (kOf idx hco).1 < D.es.length := (kOf idx hco).2
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have hj' : j < D.vs.length := hj
      have hjlt : j < D.es.length := by omega
      have hjk : j ≠ (kOf idx hco).1 := fun heq => hne_c (by simp [centreOf, heq])
      have hdist_pos : 0 < (j + D.es.length - (kOf idx hco).1) % D.es.length := by
        by_contra h0
        have heq0 : (j + D.es.length - (kOf idx hco).1) % D.es.length = 0 := by omega
        by_cases hle : (kOf idx hco).1 ≤ j
        · have h1 : j + D.es.length - (kOf idx hco).1 = (j - (kOf idx hco).1) + D.es.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j - (kOf idx hco).1 < D.es.length)] at heq0; omega
        · rw [Nat.mod_eq_of_lt (by omega : j + D.es.length - (kOf idx hco).1 < D.es.length)] at heq0; omega
      have hd_not : dOf idx hco ∉ matchListAt G L N (D.vs[j]'hj) :=
        ((oddData idx hco).hd ⟨j, hjlt⟩).2
      have hpick_e : ∃ eIdx : Fin D.es.length, G.Inc (D.vs[j]'hj) (D.es[eIdx.1]'eIdx.2) ∧
          ((eIdx.1 + D.es.length - (kOf idx hco).1) % D.es.length) % 2 = 1 := by
        by_cases hpar : ((j + D.es.length - (kOf idx hco).1) % D.es.length) % 2 = 1
        · refine ⟨⟨j, hjlt⟩, ?_, hpar⟩
          rw [D.inc_iff_endpoints]; exact Or.inl rfl
        · let pj := cycPrev hm2 ⟨j, hjlt⟩
          refine ⟨pj, ?_, ?_⟩
          · rw [D.inc_iff_endpoints]; right; simp only [hc, ↓reduceIte]
            have hnxt : (pj.1 + 1) % D.es.length = j := congrArg Fin.val (cycNext_prev hm2 ⟨j, hjlt⟩)
            simp only [hnxt]
          · have hdist_pj : (pj.1 + D.es.length - (kOf idx hco).1) % D.es.length =
                (j + D.es.length - (kOf idx hco).1) % D.es.length - 1 := by
              have hmod : (j + D.es.length - (kOf idx hco).1) % D.es.length =
                  ((pj.1 + D.es.length - (kOf idx hco).1) % D.es.length + 1) % D.es.length := by
                have hnxt : (pj.1 + 1) % D.es.length = j := congrArg Fin.val (cycNext_prev hm2 ⟨j, hjlt⟩)
                conv_lhs => rw [← hnxt]
                have h1 : (pj.1 + 1) % D.es.length + D.es.length - (kOf idx hco).1 =
                    (pj.1 + 1) % D.es.length + (D.es.length - (kOf idx hco).1) := by omega
                have h2 : (pj.1 + 1) % D.es.length + (D.es.length - (kOf idx hco).1) ≡
                    (pj.1 + 1) + (D.es.length - (kOf idx hco).1) [MOD D.es.length] :=
                  Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
                have h3 : (pj.1 + 1) + (D.es.length - (kOf idx hco).1) = (pj.1 + D.es.length - (kOf idx hco).1) + 1 := by omega
                have h4 : (pj.1 + D.es.length - (kOf idx hco).1) + 1 ≡
                    (pj.1 + D.es.length - (kOf idx hco).1) % D.es.length + 1 [MOD D.es.length] :=
                  Nat.ModEq.add_right 1 (Nat.mod_modEq _ _).symm
                rw [h1]; exact h2.trans (by rw [h3]; exact h4)
              have hlt := Nat.mod_lt (pj.1 + D.es.length - (kOf idx hco).1) (by omega : 0 < D.es.length)
              by_cases htop : (pj.1 + D.es.length - (kOf idx hco).1) % D.es.length + 1 = D.es.length
              · rw [htop, Nat.mod_self] at hmod; omega
              · rw [Nat.mod_eq_of_lt (by omega : (pj.1 + D.es.length - (kOf idx hco).1) % D.es.length + 1 < D.es.length)] at hmod; omega
            rw [hdist_pj]; omega
      obtain ⟨eIdx, hinc_e, hpar_e⟩ := hpick_e
      have hcol_e : cBaseF ((cs[idx.1]'idx.2).es[eIdx.1]'eIdx.2) = dOf idx hco := by
        rw [hcBaseF_at idx eIdx]
        exact ((Classical.choose_spec (hpreF_comp idx)).2.2.1 hc hm2 eIdx).2 hco |>.2 hpar_e
      have hne_arms : ∀ b : Bool, (cs[idx.1]'idx.2).es[eIdx.1]'eIdx.2 ≠ armEdgeOf idx hco b := by
        intro b heq
        have hoddL : D.es.length % 2 = 1 := hco.2.1
        cases b
        · simp only [armEdgeOf, Bool.false_eq_true, ↓reduceIte] at heq
          have hinj := (List.nodup_iff_injective_getElem.mp D.es_nodup)
            (a₁ := eIdx) (a₂ := cycPrev hm2 (kOf idx hco)) heq
          subst hinj
          have hdist : ((cycPrev hm2 (kOf idx hco)).1 + D.es.length - (kOf idx hco).1) % D.es.length = D.es.length - 1 := by
            simp only [cycPrev]
            by_cases hk0 : (kOf idx hco).1 = 0
            · rw [hk0, Nat.zero_add, Nat.sub_zero, Nat.mod_eq_of_lt (by omega : D.es.length - 1 < D.es.length)]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : D.es.length - 1 < D.es.length)]
            · have h1 : (kOf idx hco).1 + D.es.length - 1 = ((kOf idx hco).1 - 1) + D.es.length := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (kOf idx hco).1 - 1 < D.es.length)]
              rw [Nat.mod_eq_of_lt (by omega : (kOf idx hco).1 - 1 + D.es.length - (kOf idx hco).1 < D.es.length)]; omega
          rw [hdist] at hpar_e; omega
        · simp only [armEdgeOf, ↓reduceIte] at heq
          have hinj := (List.nodup_iff_injective_getElem.mp D.es_nodup) (a₁ := eIdx) (a₂ := kOf idx hco) heq
          subst hinj
          have h1 : (kOf idx hco).1 + D.es.length - (kOf idx hco).1 = D.es.length := by omega
          rw [h1, Nat.mod_self] at hpar_e; simp at hpar_e
      exact ⟨(cs[idx.1]'idx.2).es[eIdx.1]'eIdx.2, D.es_subset _ (List.getElem_mem _), hinc_e, hcol_e, hd_not, hne_arms⟩
    -- Define `arm`, `next`, `pair`, `mList` on `S` for `color_star_digraph`!
    let starArm : Fin cs.length → Bool → Finset C := fun idx b =>
      if h : idx ∈ S then armPairOf idx (hS_co idx h) b else ∅
    let starPair : Fin cs.length → Option (Fin cs.length) := fun idx =>
      if h : idx ∈ S then
        if hp : ∃ j, ∃ hj : j ∈ S, j ≠ idx ∧ centreOf j (hS_co j hj) = otherOf idx h then some (Classical.choose hp)
        else none
      else none
    let starNext : Fin cs.length → Option (Fin cs.length × Bool) := fun idx =>
      if h : idx ∈ S then
        if hp : ∃ j, ∃ hj : j ∈ S, j ≠ idx ∧ centreOf j (hS_co j hj) = otherOf idx h then none
        else if hn : ∃ j, ∃ hj : j ∈ S, j ≠ idx ∧ ∃ b : Bool, armFarOf j (hS_co j hj) b = otherOf idx h then
          let j := Classical.choose hn
          let b := Classical.choose (Classical.choose_spec (Classical.choose_spec hn)).2
          some (j, b)
        else none
      else none
    -- For a sink `idx ∈ S` with `starPair idx = none` and `starNext idx = none`:
    -- remove all `cBaseF`-colours of non-star-arm `F`-edges at `otherOf idx h` from `L (mOf idx h)`!
    let starArmEdges : Finset E :=
      S.biUnion (fun j => if h : j ∈ S then {armEdgeOf j (hS_co j h) false, armEdgeOf j (hS_co j h) true} else ∅)
    let starMList : Fin cs.length → Finset C := fun idx =>
      if h : idx ∈ S then
        if (starPair idx).isSome ∨ (starNext idx).isSome then L (mOf idx h)
        else L (mOf idx h) \ ((G.incEdgesIn (F \ starArmEdges) (otherOf idx h)).image cBaseF)
      else ∅
    -- Verify the hypotheses of `color_star_digraph`!
    have hstar_arm_card : ∀ idx ∈ S, ∀ b, (starArm idx b).card = 2 := by
      intro idx h b
      simp only [starArm, h, ↓reduceDIte, armPairOf]
      cases b
      · exact (oddData idx (hS_co idx h)).hAF_card
      · exact (oddData idx (hS_co idx h)).hAT_card
    have hstar_arm_ne : ∀ idx ∈ S, starArm idx false ≠ starArm idx true := by
      intro idx h
      simp only [starArm, h, ↓reduceDIte, armPairOf, Bool.false_eq_true, ↓reduceIte]
      exact (oddData idx (hS_co idx h)).hAF_ne_AT
    have hstar_next_ne : ∀ idx ∈ S, ∀ y b, starNext idx = some (y, b) → y ∈ S ∧ y ≠ idx := by
      intro idx h y b hnx
      have hsn_eq : starNext idx =
          if hp : ∃ j, ∃ hj : j ∈ S, j ≠ idx ∧ centreOf j (hS_co j hj) = otherOf idx h then none
          else if hn : ∃ j, ∃ hj : j ∈ S, j ≠ idx ∧ ∃ b : Bool, armFarOf j (hS_co j hj) b = otherOf idx h then
            let j := Classical.choose hn
            let b := Classical.choose (Classical.choose_spec (Classical.choose_spec hn)).2
            some (j, b)
          else none := by
        show (if h' : idx ∈ S then _ else _) = _
        rw [dif_pos h]
      rw [hsn_eq] at hnx
      by_cases hp : ∃ j, ∃ hj : j ∈ S, j ≠ idx ∧ centreOf j (hS_co j hj) = otherOf idx h
      · rw [dif_pos hp] at hnx; cases hnx
      · rw [dif_neg hp] at hnx
        by_cases hn : ∃ j, ∃ hj : j ∈ S, j ≠ idx ∧ ∃ b : Bool, armFarOf j (hS_co j hj) b = otherOf idx h
        · rw [dif_pos hn] at hnx
          have hpair := Option.some.inj hnx
          have hy : Classical.choose hn = y := congrArg Prod.fst hpair
          subst hy
          obtain ⟨hj, hne, _⟩ := Classical.choose_spec hn
          exact ⟨hj, hne⟩
        · rw [dif_neg hn] at hnx; cases hnx
    have hstar_mList : ∀ idx ∈ S, (if (starNext idx).isSome then 3 else 1) ≤ (starMList idx).card := by
      intro idx h
      have hsm_eq : starMList idx =
          if (starPair idx).isSome ∨ (starNext idx).isSome then L (mOf idx h)
          else L (mOf idx h) \ ((G.incEdgesIn (F \ starArmEdges) (otherOf idx h)).image cBaseF) := by
        show (if h' : idx ∈ S then _ else _) = _
        rw [dif_pos h]
      rw [hsm_eq]
      by_cases hsn : (starNext idx).isSome
      · rw [if_pos hsn, if_pos (Or.inr hsn)]
        exact hL (mOf idx h)
      · rw [if_neg hsn]
        by_cases hsp : (starPair idx).isSome
        · rw [if_pos (Or.inl hsp)]
          have := hL (mOf idx h); omega
        · rw [if_neg (by tauto)] -- `otherOf idx h` is NOT any other star's centre or arm-far-end!
          -- So at `w = otherOf idx h`, `((G.incEdgesIn (F \ starArmEdges) w).image cBaseF ∩ L (mOf idx h)).card ≤ 1`!
          let w := otherOf idx h
          have hloss_w : ((G.incEdgesIn (F \ starArmEdges) w).image cBaseF ∩ L (mOf idx h)).card ≤ 1 := by
            have hdeg_le : G.degreeIn (F \ starArmEdges) w ≤ 2 :=
              le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)) (O.deg_le_two w)
            apply one_loss_of_outside_color G (F \ starArmEdges) cBaseF w (L (mOf idx h)) hdeg_le
            by_cases hdeg2 : G.degreeIn (F \ starArmEdges) w = 2
            · right
              have hdeg2F : G.degreeIn F w = 2 := by
                have h1 : G.degreeIn F w ≤ 2 := O.deg_le_two w
                have h2 : G.degreeIn (F \ starArmEdges) w ≤ G.degreeIn F w :=
                  Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
                omega
              obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by unfold Multigraph.degreeIn at hdeg2; omega : 0 < (G.incEdgesIn (F \ starArmEdges) w).card)
              rw [Multigraph.mem_incEdgesIn] at he₀
              obtain ⟨j, i, rfl⟩ := hloc_e e₀ (Finset.sdiff_subset he₀.1)
              have hw_in_j : w ∈ (cs[j.1]'j.2).vs := by
                have hinc := he₀.2; rw [(cs[j.1]'j.2).inc_iff_endpoints] at hinc
                rcases hinc with h1 | h1 <;> rw [h1] <;> exact List.getElem_mem _
              have hP_eq : matchListAt G L N w = L (mOf idx h) :=
                matchListAt_eq_of_mem hN (hmOf_mem idx h) (G.otherEnd_inc (hmOf_inc idx h))
              by_cases hcoj : isConstOdd j
              · have hw_ne_c : w ≠ centreOf j hcoj := by
                  intro hwc
                  by_cases hji : j = idx
                  · subst j; exact G.otherEnd_ne (hmOf_inc idx h) hwc
                  · -- If `w = centreOf j hcoj` with `j ≠ idx`, then `j ∈ S` (since `mOf idx h` meets `w`!),
                    -- contradicting `starPair idx = none`!
                    have hjS : j ∈ S := Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, hcoj, mOf idx h, hmOf_mem idx h, hwc ▸ G.otherEnd_inc (hmOf_inc idx h)⟩
                    have hsp_true : (starPair idx).isSome = true := by
                      have hex : ∃ j', ∃ hj' : j' ∈ S, j' ≠ idx ∧ centreOf j' (hS_co j' hj') = otherOf idx h :=
                        ⟨j, hjS, hji, hwc.symm⟩
                      have hsp_eq : starPair idx = some (Classical.choose hex) := by
                        show (if h' : idx ∈ S then _ else _) = _
                        rw [dif_pos h, dif_pos hex]
                      rw [hsp_eq]; rfl
                    exact hsp hsp_true
                obtain ⟨e, heF, hwe, hcol, hdout, hne_arms⟩ := hnoncentre_d j hcoj w hw_in_j hw_ne_c
                have he_not_star : e ∉ starArmEdges := by
                  intro heS
                  obtain ⟨j', hj'S, hej'⟩ := Finset.mem_biUnion.mp heS
                  simp only [dif_pos hj'S, Finset.mem_insert, Finset.mem_singleton] at hej'
                  have hj'_eq : j' = j := by
                    by_contra hne_jj
                    have heD : e ∈ (cs[j.1]'j.2).es := (cs[j.1]'j.2).closed_in_F w hw_in_j e heF hwe
                    have heD' : e ∈ (cs[j'.1]'j'.2).es := by
                      rcases hej' with rfl | rfl <;> simp [armEdgeOf, List.getElem_mem]
                    exact hne_jj (Fin.ext (huniq_e j'.1 j.1 j'.2 j.2 e heD' heD))
                  subst hj'_eq
                  rcases hej' with h1 | h1
                  · exact hne_arms false h1
                  · exact hne_arms true h1
                exact ⟨e, Finset.mem_sdiff.mpr ⟨heF, he_not_star⟩, hwe, by rw [hcol, ← hP_eq]; exact hdout⟩
              · -- Good component `j`: `hpreF_comp j` gives an edge in `cs[j]` with colour outside `matchListAt w`!
                obtain ⟨eIdx, hwe, hcout⟩ := (Classical.choose_spec (hpreF_comp j)).2.2.2 hcoj w hw_in_j hdeg2F
                let e := (cs[j.1]'j.2).es[eIdx.1]'eIdx.2
                have he_not_star : e ∉ starArmEdges := by
                  intro heS
                  obtain ⟨j', hj'S, hej'⟩ := Finset.mem_biUnion.mp heS
                  simp only [dif_pos hj'S, Finset.mem_insert, Finset.mem_singleton] at hej'
                  have heD' : e ∈ (cs[j'.1]'j'.2).es := by
                    rcases hej' with h1 | h1 <;> rw [h1] <;> simp [armEdgeOf, List.getElem_mem]
                  have hj'_eq : j' = j := Fin.ext (huniq_e j'.1 j.1 j'.2 j.2 e heD' (List.getElem_mem _))
                  subst hj'_eq; exact hcoj (hS_co j' hj'S)
                exact ⟨e, Finset.mem_sdiff.mpr ⟨(cs[j.1]'j.2).es_subset _ (List.getElem_mem _), he_not_star⟩,
                  hwe, by rw [hcBaseF_at j eIdx, ← hP_eq]; exact hcout⟩
            · left; omega
          have hsd := Finset.card_sdiff_add_card_inter (L (mOf idx h))
            ((G.incEdgesIn (F \ starArmEdges) w).image cBaseF)
          rw [Finset.inter_comm] at hsd
          have hLm := hL (mOf idx h)
          change 1 ≤ (L (mOf idx h) \ (G.incEdgesIn (F \ starArmEdges) w).image cBaseF).card
          omega
    have hstar_pair_symm : ∀ idx ∈ S, ∀ y, starPair idx = some y →
        y ∈ S ∧ y ≠ idx ∧ starPair y = some idx ∧ starNext idx = none ∧ starNext y = none ∧
        starMList idx = starMList y := by
      intro idx h y hpy
      have hsp_eq : starPair idx =
          if hp : ∃ j, ∃ hj : j ∈ S, j ≠ idx ∧ centreOf j (hS_co j hj) = otherOf idx h then some (Classical.choose hp)
          else none := by
        show (if h' : idx ∈ S then _ else _) = _
        rw [dif_pos h]
      rw [hsp_eq] at hpy
      by_cases hp : ∃ j, ∃ hj : j ∈ S, j ≠ idx ∧ centreOf j (hS_co j hj) = otherOf idx h
      · rw [dif_pos hp] at hpy
        have hy_eq : Classical.choose hp = y := Option.some.inj hpy
        obtain ⟨hyS, hy_ne, hy_cen⟩ : ∃ hj : y ∈ S, y ≠ idx ∧ centreOf y (hS_co y hj) = otherOf idx h :=
          hy_eq ▸ Classical.choose_spec hp
        have hinc_y : G.Inc (otherOf idx h) (mOf y hyS) := by
          rw [← hy_cen]; exact hmOf_inc y hyS
        have hm_eq : mOf y hyS = mOf idx h :=
          hN (otherOf idx h) _ _ (hmOf_mem y hyS) (hmOf_mem idx h)
            hinc_y (G.otherEnd_inc (hmOf_inc idx h))
        have hother_y : otherOf y hyS = centreOf idx (hS_co idx h) := by
          have hend1 := G.ends_eq_otherEnd (hmOf_inc idx h)
          have hend2 := G.ends_eq_otherEnd (hmOf_inc y hyS)
          have hend2' : s(otherOf idx h, otherOf y hyS) = G.ends (mOf idx h) := by
            rw [← hy_cen, ← hm_eq]; exact hend2
          have hsym : s(otherOf idx h, otherOf y hyS) = s(centreOf idx (hS_co idx h), otherOf idx h) :=
            hend2'.trans hend1.symm
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 (G.otherEnd_ne (hmOf_inc idx h))
          · exact h2
        have hpy_ex : ∃ j, ∃ hj : j ∈ S, j ≠ y ∧ centreOf j (hS_co j hj) = otherOf y hyS :=
          ⟨idx, h, hy_ne.symm, hother_y.symm⟩
        have hpy_uniq : Classical.choose hpy_ex = idx := by
          obtain ⟨_, _, hs22⟩ := Classical.choose_spec hpy_ex
          by_contra hne
          have hv1 : centreOf idx (hS_co idx h) ∈ (cs[(Classical.choose hpy_ex).1]'(Classical.choose hpy_ex).2).vs :=
            Eq.mp (congrArg (· ∈ (cs[(Classical.choose hpy_ex).1]'(Classical.choose hpy_ex).2).vs) (hs22.trans hother_y))
              (List.getElem_mem _)
          have hv2 : centreOf idx (hS_co idx h) ∈ (cs[idx.1]'idx.2).vs := List.getElem_mem _
          exact hdisj (Classical.choose hpy_ex).1 idx.1 (Classical.choose hpy_ex).2 idx.2 (Fin.val_ne_of_ne hne) _ hv1 hv2
        have hpy_val : starPair y = some idx := by
          show (if h' : y ∈ S then _ else _) = _
          rw [dif_pos hyS, dif_pos hpy_ex, hpy_uniq]
        have hsp_i : starPair idx = some y := by
          rw [hsp_eq, dif_pos hp, hy_eq]
        have hnx_i : starNext idx = none := by
          show (if h' : idx ∈ S then _ else _) = _
          rw [dif_pos h, dif_pos hp]
        have hnx_y : starNext y = none := by
          show (if h' : y ∈ S then _ else _) = _
          rw [dif_pos hyS, dif_pos hpy_ex]
        have hml_eq : starMList idx = starMList y := by
          have h1 : starMList idx = L (mOf idx h) := by
            show (if h' : idx ∈ S then _ else _) = _
            rw [dif_pos h, if_pos (Or.inl (by rw [hsp_i]; rfl))]
          have h2 : starMList y = L (mOf y hyS) := by
            show (if h' : y ∈ S then _ else _) = _
            rw [dif_pos hyS, if_pos (Or.inl (by rw [hpy_val]; rfl))]
          rw [h1, h2, hm_eq]
        exact ⟨hyS, hy_ne, hpy_val, hnx_i, hnx_y, hml_eq⟩
      · rw [dif_neg hp] at hpy; cases hpy
    -- Solve all stars simultaneously via `color_star_digraph`!
    obtain ⟨cmStar, caStar, hcmStar_L, hcaStar_arm, hstar_loc, hstar_arrow, hstar_pair⟩ :=
      color_star_digraph S starArm hstar_arm_card hstar_arm_ne starMList starNext
        hstar_next_ne hstar_mList starPair hstar_pair_symm
    -- Step 3: Build `cF : E → C` (overwriting star arms with `caStar`), `M_star` (star matching edges),
    -- and complete every remaining matching edge `m ∈ N \ M_star` via one-loss!
    -- Helper: `armEdgeOf` is injective across `(idx ∈ S, b : Bool)`!
    have harm_inj : ∀ idx₁ h₁ b₁ idx₂ h₂ b₂,
        armEdgeOf idx₁ (hS_co idx₁ h₁) b₁ = armEdgeOf idx₂ (hS_co idx₂ h₂) b₂ → idx₁ = idx₂ ∧ b₁ = b₂ := by
      intro idx₁ h₁ b₁ idx₂ h₂ b₂ heq
      have hm1 : armEdgeOf idx₁ (hS_co idx₁ h₁) b₁ ∈ (cs[idx₁.1]'idx₁.2).es := by
        cases b₁ <;> simp [armEdgeOf, List.getElem_mem]
      have hm2 : armEdgeOf idx₂ (hS_co idx₂ h₂) b₂ ∈ (cs[idx₂.1]'idx₂.2).es := by
        cases b₂ <;> simp [armEdgeOf, List.getElem_mem]
      have hidx : idx₁ = idx₂ := Fin.ext (huniq_e idx₁.1 idx₂.1 idx₁.2 idx₂.2 _ hm1 (heq ▸ hm2))
      subst hidx
      refine ⟨rfl, ?_⟩
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        simp only [armEdgeOf, Bool.false_eq_true, ↓reduceIte] at heq
        let D := cs[idx₁.1]'idx₁.2
        have hm3 : 3 ≤ D.es.length := (oddData idx₁ (hS_co idx₁ h₁)).hm
        have hinj := (List.nodup_iff_injective_getElem.mp D.es_nodup)
          (a₁ := cycPrev (by omega) (kOf idx₁ (hS_co idx₁ h₁))) (a₂ := kOf idx₁ (hS_co idx₁ h₁)) heq
        have hval := congrArg Fin.val hinj
        simp only [cycPrev] at hval
        by_cases hk0 : (kOf idx₁ (hS_co idx₁ h₁)).1 = 0
        · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : D.es.length - 1 < D.es.length)] at hval; omega
        · have h1 : (kOf idx₁ (hS_co idx₁ h₁)).1 + D.es.length - 1 =
              ((kOf idx₁ (hS_co idx₁ h₁)).1 - 1) + D.es.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · exfalso
        simp only [armEdgeOf, Bool.false_eq_true, ↓reduceIte] at heq
        let D := cs[idx₁.1]'idx₁.2
        have hm3 : 3 ≤ D.es.length := (oddData idx₁ (hS_co idx₁ h₁)).hm
        have hinj := (List.nodup_iff_injective_getElem.mp D.es_nodup)
          (a₁ := kOf idx₁ (hS_co idx₁ h₁)) (a₂ := cycPrev (by omega) (kOf idx₁ (hS_co idx₁ h₁))) heq
        have hval := congrArg Fin.val hinj
        simp only [cycPrev] at hval
        by_cases hk0 : (kOf idx₁ (hS_co idx₁ h₁)).1 = 0
        · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : D.es.length - 1 < D.es.length)] at hval; omega
        · have h1 : (kOf idx₁ (hS_co idx₁ h₁)).1 + D.es.length - 1 =
              ((kOf idx₁ (hS_co idx₁ h₁)).1 - 1) + D.es.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rfl
    obtain ⟨cF, hcF_arm, hcF_nonarm⟩ : ∃ cF : E → C,
        (∀ idx h b, cF (armEdgeOf idx (hS_co idx h) b) = caStar idx b) ∧
        (∀ e, e ∉ starArmEdges → cF e = cBaseF e) := by
      refine ⟨fun e =>
        if h : ∃ idx, ∃ hidx : idx ∈ S, ∃ b : Bool, armEdgeOf idx (hS_co idx hidx) b = e then
          let idx := Classical.choose h
          let b := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
          caStar idx b
        else cBaseF e, ?_, ?_⟩
      · intro idx h b
        dsimp only
        have hex : ∃ idx', ∃ hidx' : idx' ∈ S, ∃ b' : Bool, armEdgeOf idx' (hS_co idx' hidx') b' = armEdgeOf idx (hS_co idx h) b :=
          ⟨idx, h, b, rfl⟩
        rw [dif_pos hex]
        have hidx' : Classical.choose hex ∈ S := (Classical.choose_spec hex).1
        have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
        obtain ⟨h1, h2⟩ := harm_inj _ hidx' _ idx h b hspec
        exact congrArg₂ caStar h1 h2
      · intro e hne
        dsimp only
        have hnot : ¬ ∃ idx, ∃ hidx : idx ∈ S, ∃ b : Bool, armEdgeOf idx (hS_co idx hidx) b = e := by
          rintro ⟨idx, h, b, rfl⟩
          apply hne
          refine Finset.mem_biUnion.mpr ⟨idx, h, ?_⟩
          simp only [dif_pos h]; cases b <;> simp
        rw [dif_neg hnot]
    -- Verify `cF` is a proper list colouring of `F`!
    have hcF_L : ∀ e ∈ F, cF e ∈ L e := by
      intro e he
      by_cases hsa : e ∈ starArmEdges
      · obtain ⟨idx, h, he_in⟩ := Finset.mem_biUnion.mp hsa
        simp only [dif_pos h, Finset.mem_insert, Finset.mem_singleton] at he_in
        rcases he_in with rfl | rfl
        · rw [hcF_arm idx h false]
          have hmem := hcaStar_arm idx h false
          simp only [starArm, h, ↓reduceDIte, armPairOf, Bool.false_eq_true, ↓reduceIte] at hmem
          exact (Finset.mem_erase.mp ((oddData idx (hS_co idx h)).hAF_sub hmem)).2
        · rw [hcF_arm idx h true]
          have hmem := hcaStar_arm idx h true
          simp only [starArm, h, ↓reduceDIte, armPairOf, ↓reduceIte] at hmem
          exact (Finset.mem_erase.mp ((oddData idx (hS_co idx h)).hAT_sub hmem)).2
      · rw [hcF_nonarm e hsa]
        obtain ⟨k, i, rfl⟩ := hloc_e e he
        rw [hcBaseF_at k i]
        exact (Classical.choose_spec (hpreF_comp k)).1 i
    have hcF_prop : G.IsProperColoringOn F cF := by
      intro v e₁ e₂ he₁ he₂ hne hinc₁ hinc₂
      obtain ⟨k₁, i₁, rfl⟩ := hloc_e e₁ he₁
      obtain ⟨k₂, i₂, rfl⟩ := hloc_e e₂ he₂
      have hv₁ : v ∈ (cs[k₁.1]'k₁.2).vs := by
        rw [(cs[k₁.1]'k₁.2).inc_iff_endpoints] at hinc₁
        rcases hinc₁ with rfl | rfl <;> exact List.getElem_mem _
      have hv₂ : v ∈ (cs[k₂.1]'k₂.2).vs := by
        rw [(cs[k₂.1]'k₂.2).inc_iff_endpoints] at hinc₂
        rcases hinc₂ with rfl | rfl <;> exact List.getElem_mem _
      have hk_eq : k₁ = k₂ := by
        ext; by_contra hkne; exact hdisj k₁.1 k₂.1 k₁.2 k₂.2 hkne v hv₁ hv₂
      subst k₂
      have hi_ne : i₁.1 ≠ i₂.1 := fun h => hne (congrArg (fun x : Fin (cs[k₁.1]'k₁.2).es.length => (cs[k₁.1]'k₁.2).es[x.1]'x.2) (Fin.ext h))
      have hadj := (cs[k₁.1]'k₁.2).adj_edges_consecutive i₁.1 i₂.1 i₁.2 i₂.2 hi_ne v hinc₁ hinc₂
      by_cases hkS : k₁ ∈ S
      · -- Star odd cycle `k₁ ∈ S`: check whether `i₁, i₂` are arms or non-arms!
        let D := cs[k₁.1]'k₁.2
        have hco := hS_co k₁ hkS
        have hc : D.isCycle = true := (oddData k₁ hco).hc
        have hm3 : 3 ≤ D.es.length := (oddData k₁ hco).hm
        have hm2 : 2 ≤ D.es.length := by omega
        have hoddL : D.es.length % 2 = 1 := by rcases hco with ⟨_, h', _⟩; exact h'
        have hklt : (kOf k₁ hco).1 < D.es.length := (kOf k₁ hco).2
        -- Helper: every adjacent pair `(j, cycNext j)` on `D` gets distinct colours under `cF`!
        have hstep_D : ∀ j : Fin D.es.length,
            cF (D.es[j.1]'j.2) ≠ cF (D.es[(cycNext hm2 j).1]'(cycNext hm2 j).2) := by
          intro j
          by_cases h1 : j = kOf k₁ hco
          · subst h1
            have harmT : D.es[(kOf k₁ hco).1]'(kOf k₁ hco).2 = armEdgeOf k₁ hco true := by simp [D, armEdgeOf]
            have hnxt_odd : (((cycNext hm2 (kOf k₁ hco)).1 + D.es.length - (kOf k₁ hco).1) % D.es.length) % 2 = 1 := by
              have hdist : ((cycNext hm2 (kOf k₁ hco)).1 + D.es.length - (kOf k₁ hco).1) % D.es.length = 1 := by
                simp only [cycNext]
                by_cases hl : (kOf k₁ hco).1 + 1 = D.es.length
                · rw [hl, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : D.es.length - (kOf k₁ hco).1 < D.es.length)]; omega
                · rw [Nat.mod_eq_of_lt (by omega : (kOf k₁ hco).1 + 1 < D.es.length)]
                  have : (kOf k₁ hco).1 + 1 + D.es.length - (kOf k₁ hco).1 = 1 + D.es.length := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hdist]
            have hnxt_not_sa : D.es[(cycNext hm2 (kOf k₁ hco)).1]'(cycNext hm2 (kOf k₁ hco)).2 ∉ starArmEdges := by
              intro hmem; obtain ⟨j', hj'S, hej'⟩ := Finset.mem_biUnion.mp hmem
              simp only [dif_pos hj'S, Finset.mem_insert, Finset.mem_singleton] at hej'
              have hj'eq : j' = k₁ := Fin.ext (huniq_e j'.1 k₁.1 j'.2 k₁.2 _
                (by rcases hej' with h' | h' <;> rw [h'] <;> simp [armEdgeOf, List.getElem_mem]) (List.getElem_mem _))
              subst j'
              rcases hej' with h' | h'
              · simp only [armEdgeOf, Bool.false_eq_true, ↓reduceIte] at h'
                have hinj := (List.nodup_iff_injective_getElem.mp D.es_nodup)
                  (a₁ := cycNext hm2 (kOf k₁ hco)) (a₂ := cycPrev hm2 (kOf k₁ hco)) h'
                have hd1 : ((cycPrev hm2 (kOf k₁ hco)).1 + D.es.length - (kOf k₁ hco).1) % D.es.length = D.es.length - 1 := by
                  simp only [cycPrev]; by_cases hk0 : (kOf k₁ hco).1 = 0
                  · rw [hk0, Nat.zero_add, Nat.sub_zero, Nat.mod_eq_of_lt (by omega : D.es.length - 1 < D.es.length)]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  · have ha1 : (kOf k₁ hco).1 + D.es.length - 1 = ((kOf k₁ hco).1 - 1) + D.es.length := by omega
                    rw [ha1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (kOf k₁ hco).1 - 1 < D.es.length)]
                    rw [Nat.mod_eq_of_lt (by omega : (kOf k₁ hco).1 - 1 + D.es.length - (kOf k₁ hco).1 < D.es.length)]; omega
                rw [hinj, hd1] at hnxt_odd; omega
              · simp only [armEdgeOf, ↓reduceIte] at h'
                have hinj := (List.nodup_iff_injective_getElem.mp D.es_nodup)
                  (a₁ := cycNext hm2 (kOf k₁ hco)) (a₂ := kOf k₁ hco) h'
                have h0 : ((kOf k₁ hco).1 + D.es.length - (kOf k₁ hco).1) % D.es.length = 0 := by
                  have : (kOf k₁ hco).1 + D.es.length - (kOf k₁ hco).1 = D.es.length := by omega
                  rw [this, Nat.mod_self]
                rw [hinj, h0] at hnxt_odd; simp at hnxt_odd
            rw [harmT, hcF_arm k₁ hkS true, hcF_nonarm _ hnxt_not_sa, hcBaseF_at k₁]
            rw [((Classical.choose_spec (hpreF_comp k₁)).2.2.1 hc hm2 _).2 hco |>.2 hnxt_odd]
            have hmem := hcaStar_arm k₁ hkS true
            simp only [starArm, hkS, ↓reduceDIte, armPairOf, ↓reduceIte] at hmem
            exact (Finset.mem_erase.mp ((oddData k₁ hco).hAT_sub hmem)).1
          · by_cases h2 : j = cycPrev hm2 (kOf k₁ hco)
            · subst h2; rw [cycNext_prev]
              have harmF : D.es[(cycPrev hm2 (kOf k₁ hco)).1]'(cycPrev hm2 (kOf k₁ hco)).2 = armEdgeOf k₁ hco false := by simp [D, armEdgeOf]
              have harmT : D.es[(kOf k₁ hco).1]'(kOf k₁ hco).2 = armEdgeOf k₁ hco true := by simp [D, armEdgeOf]
              rw [harmF, harmT, hcF_arm k₁ hkS false, hcF_arm k₁ hkS true]
              exact (hstar_loc k₁ hkS).1
            · by_cases h3 : cycNext hm2 j = kOf k₁ hco
              · exfalso; apply h2
                have := congrArg (cycPrev hm2) h3; rwa [cycPrev_next] at this
              · by_cases h4 : cycNext hm2 j = cycPrev hm2 (kOf k₁ hco)
                · have harmF : D.es[(cycNext hm2 j).1]'(cycNext hm2 j).2 = armEdgeOf k₁ hco false := by
                    rw [h4]; simp [D, armEdgeOf]
                  have hj_odd : ((j.1 + D.es.length - (kOf k₁ hco).1) % D.es.length) % 2 = 1 := by
                    have hnext_d : ((cycNext hm2 j).1 + D.es.length - (kOf k₁ hco).1) % D.es.length = D.es.length - 1 := by
                      rw [h4]; simp only [cycPrev]; by_cases hk0 : (kOf k₁ hco).1 = 0
                      · rw [hk0, Nat.zero_add, Nat.sub_zero, Nat.mod_eq_of_lt (by omega : D.es.length - 1 < D.es.length)]
                        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                      · have ha1 : (kOf k₁ hco).1 + D.es.length - 1 = ((kOf k₁ hco).1 - 1) + D.es.length := by omega
                        rw [ha1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (kOf k₁ hco).1 - 1 < D.es.length)]
                        rw [Nat.mod_eq_of_lt (by omega : (kOf k₁ hco).1 - 1 + D.es.length - (kOf k₁ hco).1 < D.es.length)]; omega
                    have hmod : ((cycNext hm2 j).1 + D.es.length - (kOf k₁ hco).1) % D.es.length =
                        ((j.1 + D.es.length - (kOf k₁ hco).1) % D.es.length + 1) % D.es.length := by
                      simp only [cycNext]
                      have ha1 : (j.1 + 1) % D.es.length + D.es.length - (kOf k₁ hco).1 =
                          (j.1 + 1) % D.es.length + (D.es.length - (kOf k₁ hco).1) := by omega
                      have ha2 : (j.1 + 1) % D.es.length + (D.es.length - (kOf k₁ hco).1) ≡
                          (j.1 + 1) + (D.es.length - (kOf k₁ hco).1) [MOD D.es.length] :=
                        Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
                      have ha3 : (j.1 + 1) + (D.es.length - (kOf k₁ hco).1) = (j.1 + D.es.length - (kOf k₁ hco).1) + 1 := by omega
                      have ha4 : (j.1 + D.es.length - (kOf k₁ hco).1) + 1 ≡
                          (j.1 + D.es.length - (kOf k₁ hco).1) % D.es.length + 1 [MOD D.es.length] :=
                        Nat.ModEq.add_right 1 (Nat.mod_modEq _ _).symm
                      rw [ha1]; exact ha2.trans (by rw [ha3]; exact ha4)
                    rw [hmod] at hnext_d
                    have hlt := Nat.mod_lt (j.1 + D.es.length - (kOf k₁ hco).1) (by omega : 0 < D.es.length)
                    by_cases htop : (j.1 + D.es.length - (kOf k₁ hco).1) % D.es.length + 1 = D.es.length
                    · rw [htop, Nat.mod_self] at hnext_d; omega
                    · rw [Nat.mod_eq_of_lt (by omega : (j.1 + D.es.length - (kOf k₁ hco).1) % D.es.length + 1 < D.es.length)] at hnext_d; omega
                  have hj_not_sa : D.es[j.1]'j.2 ∉ starArmEdges := by
                    intro hmem; obtain ⟨j', hj'S, hej'⟩ := Finset.mem_biUnion.mp hmem
                    simp only [dif_pos hj'S, Finset.mem_insert, Finset.mem_singleton] at hej'
                    have hj'eq : j' = k₁ := Fin.ext (huniq_e j'.1 k₁.1 j'.2 k₁.2 _
                      (by rcases hej' with h' | h' <;> rw [h'] <;> simp [armEdgeOf, List.getElem_mem]) (List.getElem_mem _))
                    subst j'
                    rcases hej' with h' | h'
                    · simp only [armEdgeOf, Bool.false_eq_true, ↓reduceIte] at h'
                      exact h2 ((List.nodup_iff_injective_getElem.mp D.es_nodup) (a₁ := j) (a₂ := cycPrev hm2 (kOf k₁ hco)) h')
                    · simp only [armEdgeOf, ↓reduceIte] at h'
                      exact h1 ((List.nodup_iff_injective_getElem.mp D.es_nodup) (a₁ := j) (a₂ := kOf k₁ hco) h')
                  rw [harmF, hcF_arm k₁ hkS false, hcF_nonarm _ hj_not_sa, hcBaseF_at k₁]
                  rw [((Classical.choose_spec (hpreF_comp k₁)).2.2.1 hc hm2 j).2 hco |>.2 hj_odd]
                  have hmem := hcaStar_arm k₁ hkS false
                  simp only [starArm, hkS, ↓reduceDIte, armPairOf, Bool.false_eq_true, ↓reduceIte] at hmem
                  exact (Finset.mem_erase.mp ((oddData k₁ hco).hAF_sub hmem)).1.symm
                · -- Both `j` and `cycNext j` are non-arms!
                  have hnot_sa : ∀ x : Fin D.es.length, x ≠ kOf k₁ hco → x ≠ cycPrev hm2 (kOf k₁ hco) →
                      D.es[x.1]'x.2 ∉ starArmEdges := by
                    intro x hx1 hx2 hmem; obtain ⟨j', hj'S, hej'⟩ := Finset.mem_biUnion.mp hmem
                    simp only [dif_pos hj'S, Finset.mem_insert, Finset.mem_singleton] at hej'
                    have hj'eq : j' = k₁ := Fin.ext (huniq_e j'.1 k₁.1 j'.2 k₁.2 _
                      (by rcases hej' with h' | h' <;> rw [h'] <;> simp [armEdgeOf, List.getElem_mem]) (List.getElem_mem _))
                    subst j'
                    rcases hej' with h' | h'
                    · simp only [armEdgeOf, Bool.false_eq_true, ↓reduceIte] at h'
                      exact hx2 ((List.nodup_iff_injective_getElem.mp D.es_nodup) (a₁ := x) (a₂ := cycPrev hm2 (kOf k₁ hco)) h')
                    · simp only [armEdgeOf, ↓reduceIte] at h'
                      exact hx1 ((List.nodup_iff_injective_getElem.mp D.es_nodup) (a₁ := x) (a₂ := kOf k₁ hco) h')
                  rw [hcF_nonarm _ (hnot_sa j h1 h2), hcF_nonarm _ (hnot_sa _ h3 h4), hcBaseF_at k₁, hcBaseF_at k₁]
                  exact ((Classical.choose_spec (hpreF_comp k₁)).2.2.1 hc hm2 j).2 hco |>.1 h1 h2 h3 h4
        rcases hadj with ⟨hcycf, _⟩ | ⟨_, h2 | h2⟩
        · dsimp only [D] at hc; rw [hc] at hcycf; simp at hcycf
        · have hi2 : i₂ = cycNext hm2 i₁ := Fin.ext h2
          rw [hi2]; exact hstep_D i₁
        · have hi1 : i₁ = cycNext hm2 i₂ := Fin.ext h2
          rw [hi1]; exact (hstep_D i₂).symm
      · -- `k₁ ∉ S`: neither `i₁` nor `i₂` is in `starArmEdges`!
        have hnot_sa : ∀ x : Fin (cs[k₁.1]'k₁.2).es.length, (cs[k₁.1]'k₁.2).es[x.1]'x.2 ∉ starArmEdges := by
          intro x hmem; obtain ⟨j', hj'S, hej'⟩ := Finset.mem_biUnion.mp hmem
          simp only [dif_pos hj'S, Finset.mem_insert, Finset.mem_singleton] at hej'
          have hj'eq : j' = k₁ := Fin.ext (huniq_e j'.1 k₁.1 j'.2 k₁.2 _
            (by rcases hej' with h' | h' <;> rw [h'] <;> simp [armEdgeOf, List.getElem_mem]) (List.getElem_mem _))
          subst hj'eq; exact hkS hj'S
        rw [hcF_nonarm _ (hnot_sa i₁), hcF_nonarm _ (hnot_sa i₂), hcBaseF_at k₁, hcBaseF_at k₁]
        rcases hadj with ⟨hcycf, h2 | h2⟩ | ⟨hcyc, h2 | h2⟩
        · have hi2 : i₂ = ⟨i₁.1 + 1, by omega⟩ := Fin.ext h2
          rw [hi2]; exact (Classical.choose_spec (hpreF_comp k₁)).2.1 hcycf i₁.1 (by omega)
        · have hi1 : i₁ = ⟨i₂.1 + 1, by omega⟩ := Fin.ext h2
          rw [hi1]; exact ((Classical.choose_spec (hpreF_comp k₁)).2.1 hcycf i₂.1 (by omega)).symm
        · have hm2 : 2 ≤ (cs[k₁.1]'k₁.2).es.length := by have := (cs[k₁.1]'k₁.2).len_spec; simp [hcyc] at this; exact this.2
          have hi2 : i₂ = cycNext hm2 i₁ := Fin.ext h2
          rw [hi2]; exact ((Classical.choose_spec (hpreF_comp k₁)).2.2.1 hcyc hm2 i₁).1 hkS
        · have hm2 : 2 ≤ (cs[k₁.1]'k₁.2).es.length := by have := (cs[k₁.1]'k₁.2).len_spec; simp [hcyc] at this; exact this.2
          have hi1 : i₁ = cycNext hm2 i₂ := Fin.ext h2
          rw [hi1]; exact (((Classical.choose_spec (hpreF_comp k₁)).2.2.1 hcyc hm2 i₂).1 hkS).symm
    -- Step 4: Colour the star matching edges `M_star` using `cmStar`, and complete all remaining
    -- matching edges `m ∈ N \ M_star` (each has lost ≤ 1 colour of `L m` at both endpoints)!
    let Mstar : Finset E := S.attach.image (fun x => mOf x.1 x.2)
    have hMstar_sub : Mstar ⊆ N := by
      intro m hm; obtain ⟨⟨idx, hidx⟩, _, rfl⟩ := Finset.mem_image.mp hm
      exact hmOf_mem idx hidx
    -- Consistency of `cmStar` when two stars share the same matching edge!
    have hcm_eq_of_m : ∀ idx₁ h₁ idx₂ h₂, mOf idx₁ h₁ = mOf idx₂ h₂ → cmStar idx₁ = cmStar idx₂ := by
      intro idx₁ h₁ idx₂ h₂ hmeq
      by_cases hij : idx₁ = idx₂
      · subst hij; rfl
      · -- `centreOf idx₂` is the other endpoint of `mOf idx₁ h₁` (since `centreOf idx₁ ≠ centreOf idx₂` by disjointness)!
        have hc_ne : centreOf idx₂ (hS_co idx₂ h₂) ≠ centreOf idx₁ (hS_co idx₁ h₁) := fun heq =>
          hdisj idx₁.1 idx₂.1 idx₁.2 idx₂.2 (Fin.val_ne_of_ne hij) (centreOf idx₁ (hS_co idx₁ h₁))
            (List.getElem_mem _) (heq ▸ List.getElem_mem _)
        have hc_other : centreOf idx₂ (hS_co idx₂ h₂) = otherOf idx₁ h₁ := by
          have hend := G.ends_eq_otherEnd (hmOf_inc idx₁ h₁)
          have hmem : centreOf idx₂ (hS_co idx₂ h₂) ∈ s(centreOf idx₁ (hS_co idx₁ h₁), otherOf idx₁ h₁) := by
            rw [hend, hmeq]; exact hmOf_inc idx₂ h₂
          exact (Sym2.mem_iff.mp hmem).resolve_left hc_ne
        have hp_ex : ∃ j, ∃ hj : j ∈ S, j ≠ idx₁ ∧ centreOf j (hS_co j hj) = otherOf idx₁ h₁ := ⟨idx₂, h₂, Ne.symm hij, hc_other⟩
        have hch : Classical.choose hp_ex = idx₂ := by
          obtain ⟨hs1, _, hs22⟩ := Classical.choose_spec hp_ex
          by_contra hne
          have hv1 : otherOf idx₁ h₁ ∈ (cs[(Classical.choose hp_ex).1]'(Classical.choose hp_ex).2).vs :=
            Eq.mp (congrArg (· ∈ (cs[(Classical.choose hp_ex).1]'(Classical.choose hp_ex).2).vs) hs22) (List.getElem_mem _)
          have hv2 : otherOf idx₁ h₁ ∈ (cs[idx₂.1]'idx₂.2).vs :=
            Eq.mp (congrArg (· ∈ (cs[idx₂.1]'idx₂.2).vs) hc_other) (List.getElem_mem _)
          exact hdisj (Classical.choose hp_ex).1 idx₂.1 (Classical.choose hp_ex).2 idx₂.2 (Fin.val_ne_of_ne hne)
            (otherOf idx₁ h₁) hv1 hv2
        have hsp : starPair idx₁ = some idx₂ := by
          show (if h' : idx₁ ∈ S then _ else _) = _
          rw [dif_pos h₁, dif_pos hp_ex, hch]
        exact hstar_pair idx₁ h₁ idx₂ hsp
    -- Verify `cmStar idx` avoids EVERY incident `F`-edge colour under `cF` at BOTH endpoints of `mOf idx h`!
    have hcm_valid : ∀ idx h, cmStar idx ∈ L (mOf idx h) ∧
        ∀ v, G.Inc v (mOf idx h) → ∀ e ∈ F, G.Inc v e → cF e ≠ cmStar idx := by
      intro idx h
      have hmem_mL := hcmStar_L idx h
      have hmem_L : cmStar idx ∈ L (mOf idx h) := by
        simp only [starMList, dif_pos h] at hmem_mL
        split_ifs at hmem_mL
        · exact hmem_mL
        · exact Finset.sdiff_subset hmem_mL
      refine ⟨hmem_L, fun v hvm e heF hve => ?_⟩
      have hend := G.ends_eq_otherEnd (hmOf_inc idx h)
      have hvw : v = centreOf idx (hS_co idx h) ∨ v = otherOf idx h := Sym2.mem_iff.mp (hend.symm ▸ hvm)
      rcases hvw with rfl | rfl
      · -- At centre of `idx`: the only incident `F`-edges are the two arms of `idx`!
        let D := cs[idx.1]'idx.2
        have hco := hS_co idx h
        have hc : D.isCycle = true := (oddData idx hco).hc
        have hm3 : 3 ≤ D.es.length := (oddData idx hco).hm
        have hm2 : 2 ≤ D.es.length := by omega
        have hlen : D.vs.length = D.es.length ∧ 2 ≤ D.es.length := by have := D.len_spec; simp [hc] at this; exact this
        have heD : e ∈ D.es := D.closed_in_F _ (List.getElem_mem _) e heF hve
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem heD
        rw [D.inc_iff_endpoints j hj] at hve
        simp only [hc, ↓reduceIte] at hve
        have hinj := List.nodup_iff_injective_getElem.mp D.vs_nodup
        rcases hve with h1 | h1
        · have hklt : (kOf idx hco).1 < D.vs.length := by rw [hlen.1]; exact (kOf idx hco).2
          have hjlt : j < D.vs.length := by rw [hlen.1]; exact hj
          have hjk : (⟨j, hj⟩ : Fin D.es.length) = kOf idx hco := Fin.ext (by
            have := hinj (a₁ := ⟨(kOf idx hco).1, hklt⟩) (a₂ := ⟨j, hjlt⟩) h1; simp at this; exact this.symm)
          have hjval : j = (kOf idx hco).1 := congrArg Fin.val hjk
          have he_eq : D.es[j]'hj = armEdgeOf idx hco true := by simp only [D, armEdgeOf, ↓reduceIte, hjval]
          rw [he_eq, hcF_arm idx h true]; exact (hstar_loc idx h).2.2
        · have hklt : (kOf idx hco).1 < D.vs.length := by rw [hlen.1]; exact (kOf idx hco).2
          have hjk : (⟨j, hj⟩ : Fin D.es.length) = cycPrev hm2 (kOf idx hco) := by
            have := hinj (a₁ := ⟨(kOf idx hco).1, hklt⟩)
              (a₂ := ⟨(j + 1) % D.es.length, by rw [hlen.1]; exact Nat.mod_lt _ (by omega)⟩) h1
            simp at this
            have hnxt : cycNext hm2 ⟨j, hj⟩ = kOf idx hco := Fin.ext this.symm
            have := congrArg (cycPrev hm2) hnxt; rwa [cycPrev_next] at this
          have hjval : j = (cycPrev hm2 (kOf idx hco)).1 := congrArg Fin.val hjk
          have he_eq : D.es[j]'hj = armEdgeOf idx hco false := by simp only [D, armEdgeOf, Bool.false_eq_true, ↓reduceIte, hjval]
          rw [he_eq, hcF_arm idx h false]; exact (hstar_loc idx h).2.1
      · -- At `w = otherOf idx h`!
        by_cases he_sa : e ∈ starArmEdges
        · -- `e` is an arm `(j, b)` of some star `j ∈ S`!
          obtain ⟨j, hjS, hej⟩ := Finset.mem_biUnion.mp he_sa
          simp only [dif_pos hjS, Finset.mem_insert, Finset.mem_singleton] at hej
          have hbe : ∃ b : Bool, e = armEdgeOf j (hS_co j hjS) b := by
            rcases hej with rfl | rfl; exact ⟨false, rfl⟩; exact ⟨true, rfl⟩
          obtain ⟨b, rfl⟩ := hbe
          rw [hcF_arm j hjS b]
          -- `w` is an endpoint of `armEdgeOf j b`, so `w = centreOf j` OR `w = armFarOf j b`!
          let Dj := cs[j.1]'j.2
          have hcoj := hS_co j hjS
          have hcj : Dj.isCycle = true := (oddData j hcoj).hc
          have hm3j : 3 ≤ Dj.es.length := (oddData j hcoj).hm
          have hm2j : 2 ≤ Dj.es.length := by omega
          have hw_end : otherOf idx h = centreOf j hcoj ∨ otherOf idx h = armFarOf j hcoj b := by
            cases b
            · simp only [armEdgeOf, armFarOf, Bool.false_eq_true, ↓reduceIte] at hve ⊢
              rw [Dj.inc_iff_endpoints] at hve; simp only [hcj, ↓reduceIte] at hve
              rcases hve with h1 | h1
              · exact Or.inr h1
              · left; rw [h1]; congr 1
                exact congrArg Fin.val (cycNext_prev hm2j (kOf j hcoj))
            · simp only [armEdgeOf, armFarOf, ↓reduceIte] at hve ⊢
              rw [Dj.inc_iff_endpoints] at hve; simp only [hcj, ↓reduceIte] at hve
              exact hve
          by_cases hji : j = idx
          · subst j
            cases b
            · exact (hstar_loc idx h).2.1
            · exact (hstar_loc idx h).2.2
          · rcases hw_end with hcen | hfar
            · -- `otherOf idx h = centreOf j` -> `mOf idx h = mOf j`, so `cmStar idx = cmStar j ≠ caStar j b`!
              have hmeq : mOf idx h = mOf j hjS :=
                hN (otherOf idx h) _ _ (hmOf_mem idx h) (hmOf_mem j hjS)
                  (G.otherEnd_inc (hmOf_inc idx h)) (hcen ▸ hmOf_inc j hjS)
              rw [hcm_eq_of_m idx h j hjS hmeq]
              cases b
              · exact (hstar_loc j hjS).2.1
              · exact (hstar_loc j hjS).2.2
            · -- `otherOf idx h = armFarOf j b` with `j ≠ idx`: then `starNext idx = some (j, b)`!
              have hnot_cen : ¬ ∃ j', ∃ hj' : j' ∈ S, j' ≠ idx ∧ centreOf j' (hS_co j' hj') = otherOf idx h := by
                rintro ⟨j', hj'S, _, hcen'⟩
                have hjj' : j' = j := by
                  by_contra hne
                  have hv1 : otherOf idx h ∈ (cs[j'.1]'j'.2).vs := by rw [← hcen']; exact List.getElem_mem _
                  have hv2 : otherOf idx h ∈ (cs[j.1]'j.2).vs := by rw [hfar]; cases b <;> exact List.getElem_mem _
                  exact hdisj j'.1 j.1 j'.2 j.2 (Fin.val_ne_of_ne hne) (otherOf idx h) hv1 hv2
                subst j'
                -- `centreOf j = armFarOf j b` contradicts `Dj.vs_nodup` and `Dj.es.length ≥ 3`!
                have hlenj : Dj.vs.length = Dj.es.length ∧ 2 ≤ Dj.es.length := by have := Dj.len_spec; simp [hcj] at this; exact this
                have heqv : centreOf j hcoj = armFarOf j hcoj b := hcen'.trans hfar
                cases b
                · simp only [centreOf, armFarOf, Bool.false_eq_true, ↓reduceIte] at heqv
                  have hinj := (List.nodup_iff_injective_getElem.mp Dj.vs_nodup)
                    (a₁ := ⟨(kOf j hcoj).1, by rw [hlenj.1]; exact (kOf j hcoj).2⟩)
                    (a₂ := ⟨(cycPrev hm2j (kOf j hcoj)).1, by rw [hlenj.1]; exact (cycPrev hm2j (kOf j hcoj)).2⟩) heqv
                  have hval := congrArg Fin.val hinj; simp only [cycPrev] at hval
                  have hklt : (kOf j hcoj).1 < Dj.es.length := (kOf j hcoj).2
                  by_cases hk0 : (kOf j hcoj).1 = 0
                  · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : Dj.es.length - 1 < Dj.es.length)] at hval; omega
                  · have ha1 : (kOf j hcoj).1 + Dj.es.length - 1 = ((kOf j hcoj).1 - 1) + Dj.es.length := by omega
                    rw [ha1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (kOf j hcoj).1 - 1 < Dj.es.length)] at hval; omega
                · simp only [centreOf, armFarOf, ↓reduceIte] at heqv
                  have hinj := (List.nodup_iff_injective_getElem.mp Dj.vs_nodup)
                    (a₁ := ⟨(kOf j hcoj).1, by rw [hlenj.1]; exact (kOf j hcoj).2⟩)
                    (a₂ := ⟨(cycNext hm2j (kOf j hcoj)).1, by rw [hlenj.1]; exact (cycNext hm2j (kOf j hcoj)).2⟩) heqv
                  have hval := congrArg Fin.val hinj; simp only [cycNext] at hval
                  have hklt : (kOf j hcoj).1 < Dj.es.length := (kOf j hcoj).2
                  by_cases hl : (kOf j hcoj).1 + 1 = Dj.es.length
                  · rw [hl, Nat.mod_self] at hval; omega
                  · rw [Nat.mod_eq_of_lt (by omega : (kOf j hcoj).1 + 1 < Dj.es.length)] at hval; omega
              have hnx_ex : ∃ j', ∃ hj' : j' ∈ S, j' ≠ idx ∧ ∃ b' : Bool, armFarOf j' (hS_co j' hj') b' = otherOf idx h :=
                ⟨j, hjS, hji, b, hfar.symm⟩
              have hj'_eq : Classical.choose hnx_ex = j := by
                obtain ⟨_, _, b', hb'⟩ := Classical.choose_spec hnx_ex
                by_contra hne
                have hv1 : otherOf idx h ∈ (cs[(Classical.choose hnx_ex).1]'(Classical.choose hnx_ex).2).vs :=
                  Eq.mp (congrArg (· ∈ (cs[(Classical.choose hnx_ex).1]'(Classical.choose hnx_ex).2).vs) hb')
                    (by cases b' <;> exact List.getElem_mem _)
                have hv2 : otherOf idx h ∈ (cs[j.1]'j.2).vs :=
                  Eq.mp (congrArg (· ∈ (cs[j.1]'j.2).vs) hfar.symm)
                    (by cases b <;> exact List.getElem_mem _)
                exact hdisj (Classical.choose hnx_ex).1 j.1 (Classical.choose hnx_ex).2 j.2 (Fin.val_ne_of_ne hne)
                  (otherOf idx h) hv1 hv2
              have hb'_eq : Classical.choose (Classical.choose_spec (Classical.choose_spec hnx_ex)).2 = b := by
                have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hnx_ex)).2
                have heqv : armFarOf j hcoj (Classical.choose (Classical.choose_spec (Classical.choose_spec hnx_ex)).2) = armFarOf j hcoj b := by
                  have h1 : ∀ (c1 : Fin cs.length) (hc1 : isConstOdd c1) (b' : Bool),
                      c1 = j → armFarOf c1 hc1 b' = armFarOf j hcoj b → armFarOf j hcoj b' = armFarOf j hcoj b := by
                    rintro _ _ _ rfl h'; exact h'
                  exact h1 (Classical.choose hnx_ex) (hS_co _ (Classical.choose_spec hnx_ex).1) _ hj'_eq (hs.trans hfar)
                generalize hb'def : Classical.choose (Classical.choose_spec (Classical.choose_spec hnx_ex)).2 = b' at heqv ⊢
                cases b' <;> cases b
                · rfl
                · exfalso
                  have hlenj : Dj.vs.length = Dj.es.length ∧ 2 ≤ Dj.es.length := by have := Dj.len_spec; simp [hcj] at this; exact this
                  simp only [armFarOf, Bool.false_eq_true, ↓reduceIte] at heqv
                  have hinj := (List.nodup_iff_injective_getElem.mp Dj.vs_nodup)
                    (a₁ := ⟨(cycPrev hm2j (kOf j hcoj)).1, by rw [hlenj.1]; exact (cycPrev hm2j (kOf j hcoj)).2⟩)
                    (a₂ := ⟨(cycNext hm2j (kOf j hcoj)).1, by rw [hlenj.1]; exact (cycNext hm2j (kOf j hcoj)).2⟩) heqv
                  have hval := congrArg Fin.val hinj; simp only [cycPrev, cycNext] at hval
                  have hmod : ((kOf j hcoj).1 + Dj.es.length - 1 + 2) % Dj.es.length =
                      ((kOf j hcoj).1 + 1) % Dj.es.length := by
                    have : (kOf j hcoj).1 + Dj.es.length - 1 + 2 = (kOf j hcoj).1 + 1 + Dj.es.length := by omega
                    rw [this, Nat.add_mod_right]
                  have h2 : (((kOf j hcoj).1 + Dj.es.length - 1) % Dj.es.length + 2) % Dj.es.length =
                      ((kOf j hcoj).1 + 1) % Dj.es.length := by
                    rw [← hmod]; exact Nat.ModEq.add_right 2 (Nat.mod_modEq _ _)
                  rw [hval] at h2
                  have hlt := Nat.mod_lt ((kOf j hcoj).1 + 1) (by omega : 0 < Dj.es.length)
                  set a := ((kOf j hcoj).1 + 1) % Dj.es.length
                  by_cases h1 : a + 2 < Dj.es.length
                  · rw [Nat.mod_eq_of_lt h1] at h2; omega
                  · have h3 : a + 2 = (a + 2 - Dj.es.length) + Dj.es.length := by omega
                    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
                · exfalso
                  have hlenj : Dj.vs.length = Dj.es.length ∧ 2 ≤ Dj.es.length := by have := Dj.len_spec; simp [hcj] at this; exact this
                  simp only [armFarOf, Bool.false_eq_true, ↓reduceIte] at heqv
                  have hinj := (List.nodup_iff_injective_getElem.mp Dj.vs_nodup)
                    (a₁ := ⟨(cycNext hm2j (kOf j hcoj)).1, by rw [hlenj.1]; exact (cycNext hm2j (kOf j hcoj)).2⟩)
                    (a₂ := ⟨(cycPrev hm2j (kOf j hcoj)).1, by rw [hlenj.1]; exact (cycPrev hm2j (kOf j hcoj)).2⟩) heqv
                  have hval := congrArg Fin.val hinj; simp only [cycPrev, cycNext] at hval
                  have hmod : ((kOf j hcoj).1 + Dj.es.length - 1 + 2) % Dj.es.length =
                      ((kOf j hcoj).1 + 1) % Dj.es.length := by
                    have : (kOf j hcoj).1 + Dj.es.length - 1 + 2 = (kOf j hcoj).1 + 1 + Dj.es.length := by omega
                    rw [this, Nat.add_mod_right]
                  have h2 : (((kOf j hcoj).1 + Dj.es.length - 1) % Dj.es.length + 2) % Dj.es.length =
                      ((kOf j hcoj).1 + 1) % Dj.es.length := by
                    rw [← hmod]; exact Nat.ModEq.add_right 2 (Nat.mod_modEq _ _)
                  rw [← hval] at h2
                  have hlt := Nat.mod_lt ((kOf j hcoj).1 + 1) (by omega : 0 < Dj.es.length)
                  set a := ((kOf j hcoj).1 + 1) % Dj.es.length
                  by_cases h1 : a + 2 < Dj.es.length
                  · rw [Nat.mod_eq_of_lt h1] at h2; omega
                  · have h3 : a + 2 = (a + 2 - Dj.es.length) + Dj.es.length := by omega
                    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
                · rfl
              have hsnx : starNext idx = some (j, b) := by
                show (if h' : idx ∈ S then _ else _) = _
                rw [dif_pos h, dif_neg hnot_cen, dif_pos hnx_ex]
                exact congrArg some (Prod.ext hj'_eq hb'_eq)
              exact (hstar_arrow idx h j b hsnx).symm
        · -- `e ∉ starArmEdges`: `cF e = cBaseF e`!
          rw [hcF_nonarm e he_sa]
          by_cases hsp_sn : (starPair idx).isSome ∨ (starNext idx).isSome
          · -- If `starPair idx = some j`, then `otherOf idx h = centreOf j`, whose ONLY `F`-edges are in `starArmEdges`!
            -- If `starNext idx = some (j, b)`, then `otherOf idx h = armFarOf j b`, whose OTHER `F`-edge has colour `dOf j ∉ L (mOf idx h)`!
            rcases hsp_sn with hsp | hsn
            · obtain ⟨j, hjp⟩ := Option.isSome_iff_exists.mp hsp
              have hp := hstar_pair_symm idx h j hjp
              have hsp_eq : starPair idx =
                  if hpe : ∃ j', ∃ hj' : j' ∈ S, j' ≠ idx ∧ centreOf j' (hS_co j' hj') = otherOf idx h then some (Classical.choose hpe)
                  else none := by
                show (if h' : idx ∈ S then _ else _) = _
                rw [dif_pos h]
              rw [hsp_eq] at hjp
              by_cases hpe : ∃ j', ∃ hj' : j' ∈ S, j' ≠ idx ∧ centreOf j' (hS_co j' hj') = otherOf idx h
              · rw [dif_pos hpe] at hjp
                have hj_eq : Classical.choose hpe = j := Option.some.inj hjp
                subst hj_eq
                obtain ⟨_, _, hcen⟩ := Classical.choose_spec hpe
                -- Every `F`-edge at `centreOf j` IS a star arm -> contradicts `he_sa`!
                exfalso; apply he_sa
                let Dj := cs[(Classical.choose hpe).1]'(Classical.choose hpe).2
                have hcoj := hS_co _ hp.1
                have hcj : Dj.isCycle = true := (oddData _ hcoj).hc
                have hm3j : 3 ≤ Dj.es.length := (oddData _ hcoj).hm
                have hm2j : 2 ≤ Dj.es.length := by omega
                have hlenj : Dj.vs.length = Dj.es.length ∧ 2 ≤ Dj.es.length := by have := Dj.len_spec; simp [hcj] at this; exact this
                have heD : e ∈ Dj.es := Dj.closed_in_F _ (hcen ▸ List.getElem_mem _) e heF hve
                obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem heD
                rw [← hcen, Dj.inc_iff_endpoints t ht] at hve; simp only [hcj, ↓reduceIte] at hve
                have hinj := List.nodup_iff_injective_getElem.mp Dj.vs_nodup
                refine Finset.mem_biUnion.mpr ⟨Classical.choose hpe, hp.1, ?_⟩
                simp only [dif_pos hp.1, Finset.mem_insert, Finset.mem_singleton]
                have hklt : (kOf _ hcoj).1 < Dj.vs.length := by rw [hlenj.1]; exact (kOf _ hcoj).2
                have htlt : t < Dj.vs.length := by rw [hlenj.1]; exact ht
                rcases hve with h1 | h1
                · right
                  have ht_eq : (⟨t, ht⟩ : Fin Dj.es.length) = kOf _ hcoj := Fin.ext (by
                    have := hinj (a₁ := ⟨(kOf _ hcoj).1, hklt⟩) (a₂ := ⟨t, htlt⟩) h1; simp at this; exact this.symm)
                  have htval : t = (kOf _ hcoj).1 := congrArg Fin.val ht_eq
                  simp only [Dj, armEdgeOf, ↓reduceIte, htval]
                · left
                  have ht_eq : (⟨t, ht⟩ : Fin Dj.es.length) = cycPrev hm2j (kOf _ hcoj) := by
                    have := hinj (a₁ := ⟨(kOf _ hcoj).1, hklt⟩)
                      (a₂ := ⟨(t + 1) % Dj.es.length, by rw [hlenj.1]; exact Nat.mod_lt _ (by omega)⟩) h1
                    simp at this
                    have hnxt : cycNext hm2j ⟨t, ht⟩ = kOf _ hcoj := Fin.ext this.symm
                    have := congrArg (cycPrev hm2j) hnxt; rwa [cycPrev_next] at this
                  have htval : t = (cycPrev hm2j (kOf _ hcoj)).1 := congrArg Fin.val ht_eq
                  simp only [Dj, armEdgeOf, Bool.false_eq_true, ↓reduceIte, htval]
              · rw [dif_neg hpe] at hjp; cases hjp
            · obtain ⟨⟨j, b⟩, hjb⟩ := Option.isSome_iff_exists.mp hsn
              have hjS : j ∈ S := (hstar_next_ne idx h j b hjb).1
              have hcoj := hS_co j hjS
              -- `otherOf idx h = armFarOf j b`, which is a non-centre vertex of `j`, so its non-arm `F`-edge `e`
              -- MUST be the unique `dOf j`-coloured edge there, and `dOf j ∉ L (mOf idx h)`!
              have hfar : armFarOf j hcoj b = otherOf idx h := by
                have hsn_eq : starNext idx =
                    if hp : ∃ j', ∃ hj' : j' ∈ S, j' ≠ idx ∧ centreOf j' (hS_co j' hj') = otherOf idx h then none
                    else if hn : ∃ j', ∃ hj' : j' ∈ S, j' ≠ idx ∧ ∃ b' : Bool, armFarOf j' (hS_co j' hj') b' = otherOf idx h then
                      let j' := Classical.choose hn
                      let b' := Classical.choose (Classical.choose_spec (Classical.choose_spec hn)).2
                      some (j', b')
                    else none := by
                  show (if h' : idx ∈ S then _ else _) = _
                  rw [dif_pos h]
                rw [hsn_eq] at hjb
                by_cases hp : ∃ j', ∃ hj' : j' ∈ S, j' ≠ idx ∧ centreOf j' (hS_co j' hj') = otherOf idx h
                · rw [dif_pos hp] at hjb; cases hjb
                · rw [dif_neg hp] at hjb
                  by_cases hn : ∃ j', ∃ hj' : j' ∈ S, j' ≠ idx ∧ ∃ b' : Bool, armFarOf j' (hS_co j' hj') b' = otherOf idx h
                  · rw [dif_pos hn] at hjb
                    have hpair := Option.some.inj hjb
                    have hj_eq : Classical.choose hn = j := congrArg Prod.fst hpair
                    have hb_eq : Classical.choose (Classical.choose_spec (Classical.choose_spec hn)).2 = b := congrArg Prod.snd hpair
                    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hn)).2
                    rw [hb_eq] at hspec
                    have h1' : ∀ (c1 : Fin cs.length) (hc1 : isConstOdd c1),
                        c1 = j → armFarOf c1 hc1 b = otherOf idx h → armFarOf j hcoj b = otherOf idx h := by
                      rintro _ _ rfl h'; exact h'
                    exact h1' (Classical.choose hn) (hS_co _ (Classical.choose_spec hn).1) hj_eq hspec
                  · rw [dif_neg hn] at hjb; cases hjb
              let Dj := cs[j.1]'j.2
              have hcj : Dj.isCycle = true := (oddData j hcoj).hc
              have hm3j : 3 ≤ Dj.es.length := (oddData j hcoj).hm
              have hm2j : 2 ≤ Dj.es.length := by omega
              have hlenj : Dj.vs.length = Dj.es.length ∧ 2 ≤ Dj.es.length := by have := Dj.len_spec; simp [hcj] at this; exact this
              have hw_in : otherOf idx h ∈ Dj.vs := by rw [← hfar]; cases b <;> exact List.getElem_mem _
              have hw_ne_c : otherOf idx h ≠ centreOf j hcoj := by
                intro hwc; have heqv : centreOf j hcoj = armFarOf j hcoj b := hwc.symm.trans hfar.symm
                have hklt : (kOf j hcoj).1 < Dj.es.length := (kOf j hcoj).2
                cases b
                · simp only [centreOf, armFarOf, Bool.false_eq_true, ↓reduceIte] at heqv
                  have hinj := (List.nodup_iff_injective_getElem.mp Dj.vs_nodup)
                    (a₁ := ⟨(kOf j hcoj).1, by rw [hlenj.1]; exact (kOf j hcoj).2⟩)
                    (a₂ := ⟨(cycPrev hm2j (kOf j hcoj)).1, by rw [hlenj.1]; exact (cycPrev hm2j (kOf j hcoj)).2⟩) heqv
                  have hval := congrArg Fin.val hinj; simp only [cycPrev] at hval
                  by_cases hk0 : (kOf j hcoj).1 = 0
                  · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : Dj.es.length - 1 < Dj.es.length)] at hval; omega
                  · have ha1 : (kOf j hcoj).1 + Dj.es.length - 1 = ((kOf j hcoj).1 - 1) + Dj.es.length := by omega
                    rw [ha1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (kOf j hcoj).1 - 1 < Dj.es.length)] at hval; omega
                · simp only [centreOf, armFarOf, ↓reduceIte] at heqv
                  have hinj := (List.nodup_iff_injective_getElem.mp Dj.vs_nodup)
                    (a₁ := ⟨(kOf j hcoj).1, by rw [hlenj.1]; exact (kOf j hcoj).2⟩)
                    (a₂ := ⟨(cycNext hm2j (kOf j hcoj)).1, by rw [hlenj.1]; exact (cycNext hm2j (kOf j hcoj)).2⟩) heqv
                  have hval := congrArg Fin.val hinj; simp only [cycNext] at hval
                  by_cases hl : (kOf j hcoj).1 + 1 = Dj.es.length
                  · rw [hl, Nat.mod_self] at hval; omega
                  · rw [Nat.mod_eq_of_lt (by omega : (kOf j hcoj).1 + 1 < Dj.es.length)] at hval; omega
              obtain ⟨ed, hedF, hwed, hcold, hdout, hne_arms⟩ := hnoncentre_d j hcoj (otherOf idx h) hw_in hw_ne_c
              -- At `otherOf idx h = armFarOf j b`, the two incident `F`-edges are `armEdgeOf j b` and `ed`!
              have he_eq_ed : e = ed := by
                have hinc_arm : G.Inc (otherOf idx h) (armEdgeOf j hcoj b) := by
                  rw [← hfar]; cases b
                  · simp only [armEdgeOf, armFarOf, Bool.false_eq_true, ↓reduceIte]
                    rw [Dj.inc_iff_endpoints]; exact Or.inl rfl
                  · simp only [armEdgeOf, armFarOf, ↓reduceIte]
                    rw [Dj.inc_iff_endpoints]; right; simp only [hcj, ↓reduceIte]; rfl
                have hne_arm_ed : armEdgeOf j hcoj b ≠ ed := (hne_arms b).symm
                have hpair_sub : ({armEdgeOf j hcoj b, ed} : Finset E) ⊆ G.incEdgesIn F (otherOf idx h) := by
                  intro x hx; simp at hx; rcases hx with rfl | rfl
                  · exact Multigraph.mem_incEdgesIn.mpr ⟨Dj.es_subset _ (by cases b <;> simp [Dj, armEdgeOf, List.getElem_mem]), hinc_arm⟩
                  · exact Multigraph.mem_incEdgesIn.mpr ⟨hedF, hwed⟩
                have hpair_eq : ({armEdgeOf j hcoj b, ed} : Finset E) = G.incEdgesIn F (otherOf idx h) := by
                  apply Finset.eq_of_subset_of_card_le hpair_sub
                  rw [Finset.card_pair hne_arm_ed]; exact O.deg_le_two _
                have hmem_e : e ∈ ({armEdgeOf j hcoj b, ed} : Finset E) := by
                  rw [hpair_eq]; exact Multigraph.mem_incEdgesIn.mpr ⟨heF, hve⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_e
                rcases hmem_e with rfl | rfl
                · exfalso; apply he_sa; refine Finset.mem_biUnion.mpr ⟨j, hjS, ?_⟩
                  simp only [dif_pos hjS]; cases b <;> simp
                · rfl
              rw [he_eq_ed, hcold]
              have hP_eq : matchListAt G L N (otherOf idx h) = L (mOf idx h) :=
                matchListAt_eq_of_mem hN (hmOf_mem idx h) (G.otherEnd_inc (hmOf_inc idx h))
              rw [hP_eq] at hdout
              exact fun heq => hdout (heq ▸ hmem_L)
          · -- Sink without `starPair` or `starNext`: `cmStar idx ∈ L (mOf idx h) \ (incEdgesIn (F \ starArmEdges) w).image cBaseF`!
            simp only [starMList, dif_pos h, if_neg hsp_sn, Finset.mem_sdiff] at hmem_mL
            intro heq; apply hmem_mL.2
            exact Finset.mem_image.mpr ⟨e, Multigraph.mem_incEdgesIn.mpr ⟨Finset.mem_sdiff.mpr ⟨heF, he_sa⟩, hve⟩, heq⟩
    -- Step 5: Every remaining matching edge `m ∈ N \ Mstar` has lost ≤ 1 colour of `L m` at each endpoint!
    have hloss_rem : ∀ m ∈ N \ Mstar, ∀ v, G.Inc v m → ((G.incEdgesIn F v).image cF ∩ L m).card ≤ 1 := by
      intro m hm v hvm
      have hmN : m ∈ N := (Finset.mem_sdiff.mp hm).1
      have hmNotStar : m ∉ Mstar := (Finset.mem_sdiff.mp hm).2
      apply one_loss_of_outside_color G F cF v (L m) (O.deg_le_two v)
      by_cases hdeg2 : G.degreeIn F v = 2
      · right
        obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by unfold Multigraph.degreeIn at hdeg2; omega : 0 < (G.incEdgesIn F v).card)
        rw [Multigraph.mem_incEdgesIn] at he₀
        obtain ⟨j, _, rfl⟩ := hloc_e e₀ he₀.1
        have hv_in : v ∈ (cs[j.1]'j.2).vs := by
          have hinc := he₀.2; rw [(cs[j.1]'j.2).inc_iff_endpoints] at hinc
          rcases hinc with rfl | rfl <;> exact List.getElem_mem _
        have hP_eq : matchListAt G L N v = L m := matchListAt_eq_of_mem hN hmN hvm
        by_cases hcoj : isConstOdd j
        · have hv_ne_c : v ≠ centreOf j hcoj := by
            intro hvc
            have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoj, m, hmN, hvc ▸ hvm⟩
            have hmeq : mOf j hjS = m := hN v _ _ (hmOf_mem j hjS) hmN (hvc ▸ hmOf_inc j hjS) hvm
            exact hmNotStar (Finset.mem_image.mpr ⟨⟨j, hjS⟩, Finset.mem_attach _ _, hmeq⟩)
          obtain ⟨e, heF, hve, hcol, hdout, hne_arms⟩ := hnoncentre_d j hcoj v hv_in hv_ne_c
          have he_not_sa : e ∉ starArmEdges := by
            intro heS; obtain ⟨j', hj'S, hej'⟩ := Finset.mem_biUnion.mp heS
            simp only [dif_pos hj'S, Finset.mem_insert, Finset.mem_singleton] at hej'
            have heD : e ∈ (cs[j.1]'j.2).es := (cs[j.1]'j.2).closed_in_F v hv_in e heF hve
            have heD' : e ∈ (cs[j'.1]'j'.2).es := by
              rcases hej' with h1 | h1 <;> rw [h1] <;> simp [armEdgeOf, List.getElem_mem]
            have hj'eq : j' = j := Fin.ext (huniq_e j'.1 j.1 j'.2 j.2 e heD' heD)
            subst j'
            rcases hej' with h1 | h1; exact hne_arms false h1; exact hne_arms true h1
          exact ⟨e, heF, hve, by rw [hcF_nonarm e he_not_sa, hcol, ← hP_eq]; exact hdout⟩
        · obtain ⟨eIdx, hve, hcout⟩ := (Classical.choose_spec (hpreF_comp j)).2.2.2 hcoj v hv_in hdeg2
          let e := (cs[j.1]'j.2).es[eIdx.1]'eIdx.2
          have he_not_sa : e ∉ starArmEdges := by
            intro heS; obtain ⟨j', hj'S, hej'⟩ := Finset.mem_biUnion.mp heS
            simp only [dif_pos hj'S, Finset.mem_insert, Finset.mem_singleton] at hej'
            have heD' : e ∈ (cs[j'.1]'j'.2).es := by
              rcases hej' with h1 | h1 <;> rw [h1] <;> simp [armEdgeOf, List.getElem_mem]
            have hj'eq : j' = j := Fin.ext (huniq_e j'.1 j.1 j'.2 j.2 e heD' (List.getElem_mem _))
            subst j'; exact hcoj (hS_co j hj'S)
          exact ⟨e, (cs[j.1]'j.2).es_subset _ (List.getElem_mem _), hve,
            by rw [hcF_nonarm e he_not_sa, hcBaseF_at j eIdx, ← hP_eq]; exact hcout⟩
      · left; have hle : G.degreeIn F v ≤ 2 := O.deg_le_two v; omega
    -- Pick a valid colour for every `m ∈ N \ Mstar` and combine!
    have hpick_rem : ∀ m ∈ N \ Mstar, ∃ x ∈ L m, ∀ v, G.Inc v m → ∀ e ∈ F, G.Inc v e → cF e ≠ x := by
      intro m hm
      obtain ⟨u, w, hend⟩ := G.exists_ends m
      have hu : G.Inc u m := by change u ∈ G.ends m; rw [hend]; simp
      have hw : G.Inc w m := by change w ∈ G.ends m; rw [hend]; simp
      let badU := (G.incEdgesIn F u).image cF ∩ L m
      let badW := (G.incEdgesIn F w).image cF ∩ L m
      have hbad_le : (badU ∪ badW).card ≤ 2 :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add (hloss_rem m hm u hu) (hloss_rem m hm w hw))
      have hpos : 0 < (L m \ (badU ∪ badW)).card := by
        have h1 := Finset.card_sdiff_add_card_inter (L m) (badU ∪ badW)
        have h2 : (L m ∩ (badU ∪ badW)).card ≤ (badU ∪ badW).card := Finset.card_le_card Finset.inter_subset_right
        have h3 := hL m; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_sdiff, Finset.mem_union] at hx
      refine ⟨x, hx.1, fun v hv e he hve heq => ?_⟩
      change v ∈ G.ends m at hv
      rcases Sym2.mem_iff.mp (hend ▸ hv) with rfl | rfl
      · exact hx.2 (Or.inl (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨e, Multigraph.mem_incEdgesIn.mpr ⟨he, hve⟩, heq⟩, hx.1⟩))
      · exact hx.2 (Or.inr (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨e, Multigraph.mem_incEdgesIn.mpr ⟨he, hve⟩, heq⟩, hx.1⟩))
    let c : E → C := fun e =>
      if h : ∃ idx, ∃ hidx : idx ∈ S, mOf idx hidx = e then cmStar (Classical.choose h)
      else if hr : e ∈ N \ Mstar then Classical.choose (hpick_rem e hr)
      else cF e
    have hc_star_m : ∀ idx h, c (mOf idx h) = cmStar idx := by
      intro idx h
      have hex : ∃ idx', ∃ hidx' : idx' ∈ S, mOf idx' hidx' = mOf idx h := ⟨idx, h, rfl⟩
      simp only [c, dif_pos hex]
      obtain ⟨hidx', heq'⟩ := Classical.choose_spec hex
      exact hcm_eq_of_m _ hidx' idx h heq'
    have hc_F : ∀ e ∈ F, c e = cF e := by
      intro e he
      have hnN : e ∉ N := (Finset.mem_sdiff.mp he).2
      have hns : ¬ ∃ idx, ∃ hidx : idx ∈ S, mOf idx hidx = e := fun ⟨idx, h, heq⟩ => hnN (heq ▸ hmOf_mem idx h)
      have hnr : e ∉ N \ Mstar := fun h => hnN (Finset.mem_sdiff.mp h).1
      simp only [c, dif_neg hns, dif_neg hnr]
    refine ⟨c, ?_, ?_⟩
    · intro e
      by_cases hs : ∃ idx, ∃ hidx : idx ∈ S, mOf idx hidx = e
      · obtain ⟨idx, h, rfl⟩ := hs
        rw [hc_star_m idx h]; exact (hcm_valid idx h).1
      · by_cases hr : e ∈ N \ Mstar
        · simp only [c, dif_neg hs, dif_pos hr]; exact (Classical.choose_spec (hpick_rem e hr)).1
        · have heF : e ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun heN => by
            apply hr; refine Finset.mem_sdiff.mpr ⟨heN, fun hM => ?_⟩
            obtain ⟨⟨idx, hidx⟩, _, rfl⟩ := Finset.mem_image.mp hM
            exact hs ⟨idx, hidx, rfl⟩⟩
          rw [hc_F e heF]; exact hcF_L e heF
    · intro v e₁ e₂ hne h₁ h₂
      by_cases he1N : e₁ ∈ N <;> by_cases he2N : e₂ ∈ N
      · exact absurd (hN v e₁ e₂ he1N he2N h₁ h₂) hne
      · have he2F : e₂ ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he2N⟩
        rw [hc_F e₂ he2F]
        by_cases hs1 : ∃ idx, ∃ hidx : idx ∈ S, mOf idx hidx = e₁
        · obtain ⟨idx, hidx, rfl⟩ := hs1
          rw [hc_star_m idx hidx]
          exact ((hcm_valid idx hidx).2 v h₁ e₂ he2F h₂).symm
        · have hr1 : e₁ ∈ N \ Mstar := Finset.mem_sdiff.mpr ⟨he1N, fun hM => by
            obtain ⟨⟨idx, hidx⟩, _, rfl⟩ := Finset.mem_image.mp hM; exact hs1 ⟨idx, hidx, rfl⟩⟩
          simp only [c, dif_neg hs1, dif_pos hr1]
          exact ((Classical.choose_spec (hpick_rem e₁ hr1)).2 v h₁ e₂ he2F h₂).symm
      · have he1F : e₁ ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he1N⟩
        rw [hc_F e₁ he1F]
        by_cases hs2 : ∃ idx, ∃ hidx : idx ∈ S, mOf idx hidx = e₂
        · obtain ⟨idx, hidx, rfl⟩ := hs2
          rw [hc_star_m idx hidx]
          exact (hcm_valid idx hidx).2 v h₂ e₁ he1F h₁
        · have hr2 : e₂ ∈ N \ Mstar := Finset.mem_sdiff.mpr ⟨he2N, fun hM => by
            obtain ⟨⟨idx, hidx⟩, _, rfl⟩ := Finset.mem_image.mp hM; exact hs2 ⟨idx, hidx, rfl⟩⟩
          simp only [c, dif_neg hs2, dif_pos hr2]
          exact (Classical.choose_spec (hpick_rem e₂ hr2)).2 v h₂ e₁ he1F h₁
      · have he1F : e₁ ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he1N⟩
        have he2F : e₂ ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he2N⟩
        rw [hc_F e₁ he1F, hc_F e₂ he2F]
        exact hcF_prop v e₁ e₂ he1F he2F hne h₁ h₂

/-- Theorem 3.1 (`n:distinct`, Case 2): In any finite loopless bridgeless cubic multigraph,
lists of size 3 that differ on any two distinct incident edges suffice (taking Petersen's
perfect-matching theorem as an explicit typed hypothesis). -/
theorem theorem_3_1_distinct_bridgeless_cubic (G : Multigraph V E) (L : E → Finset C)
    (hL : ∀ e, (L e).card = 3)
    (hdist : G.DistinctIncidentLists L)
    (hbridge : G.IsBridgeless)
    (hcubic : G.IsCubic)
    (hPetersen : G.IsBridgeless → G.IsCubic → ∃ N : Finset E, G.IsPerfectMatching N) :
    G.ListsSuffice L := by
  classical
  obtain ⟨N, hN, hNcov⟩ := hPetersen hbridge hcubic
  let F := Finset.univ \ N
  have hdegF : ∀ v, G.degreeIn F v ≤ 2 := by
    intro v
    obtain ⟨m, hmN, hvm⟩ := hNcov v
    have hdisj : Disjoint (G.incEdgesIn F v) {m} := by
      rw [Finset.disjoint_singleton_right, Multigraph.mem_incEdgesIn]
      intro h; exact (Finset.mem_sdiff.mp h.1).2 hmN
    have hsub : G.incEdgesIn F v ∪ {m} ⊆ G.incEdges v := by
      intro e he; rw [Finset.mem_union, Multigraph.mem_incEdgesIn, Finset.mem_singleton] at he
      rw [Multigraph.mem_incEdges]; rcases he with ⟨_, h⟩ | rfl; exact h; exact hvm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton] at hcard
    have h3 := hcubic v; unfold Multigraph.degree at h3; unfold Multigraph.degreeIn; omega
  obtain ⟨O⟩ := exists_orientedSubgraph_of_maxDegTwo G F hdegF
  apply theorem_4_1_directions G L (fun v => le_of_eq (hcubic v)) N hN (fun v _ => hNcov v) O
    (fun e => le_of_eq (hL e).symm)
  · intro v _ e heF hdir
    obtain ⟨m, hmN, hvm⟩ := hNcov v
    rw [matchListAt_eq_of_mem hN hmN hvm]
    have hne : e ≠ m := fun heq => (Finset.mem_sdiff.mp heF).2 (heq ▸ hmN)
    have hinc_e : G.Inc v e := hdir ▸ O.tail_inc heF
    have hLne : L e ≠ L m := hdist v e m hne hinc_e hvm
    by_contra hmt
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hmt
    exact hLne (Finset.eq_of_subset_of_card_le hmt (by rw [hL e, hL m]))
  · intro D _ hc _
    right
    have hm2 : 2 ≤ D.es.length := by have := D.len_spec; simp [hc] at this; exact this.2
    refine ⟨hm2, ⟨0, by omega⟩, ?_⟩
    have hlen : D.vs.length = D.es.length ∧ 2 ≤ D.es.length := by have := D.len_spec; simp [hc] at this; exact this
    have hne_e : D.es[0]'(by omega) ≠ D.es[(cycNext hm2 ⟨0, by omega⟩).1]'(cycNext hm2 ⟨0, by omega⟩).2 := by
      intro heq
      have hinj := (List.nodup_iff_injective_getElem.mp D.es_nodup)
        (a₁ := ⟨0, by omega⟩) (a₂ := cycNext hm2 ⟨0, by omega⟩) heq
      have hv := congrArg Fin.val hinj
      simp only [cycNext, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < D.es.length)] at hv
      omega
    let w := D.vs[1 % D.es.length]'(by rw [hlen.1]; exact Nat.mod_lt _ (by omega))
    have hinc1 : G.Inc w (D.es[0]'(by omega)) := by
      rw [D.inc_iff_endpoints]; right; simp [hc, w]
    have hinc2 : G.Inc w (D.es[(cycNext hm2 ⟨0, by omega⟩).1]'(cycNext hm2 ⟨0, by omega⟩).2) := by
      rw [D.inc_iff_endpoints]; left; simp [cycNext, w]
    exact hdist w _ _ hne_e hinc1 hinc2

end DirectionsMain

end LocalListEdgeColouring
