-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalListEdgeColouring.Core

import Mathlib.Tactic

@[expose] public section

namespace LocalListEdgeColouring

/-!
# Part I (Sections 3–4): Distinct Incident Lists, General k-Colour Union Condition,
and Directed Matchings Covering Degree-Three Vertices

Proves:
- `complete_matching_of_one_loss` (reusable one-loss completion lemma)
- `glue_component_colorings` (reusable component-wise colouring assembly)
- `theorem_3_1_distinct_three_colorable` (Theorem `n:distinct`, Case 1)
- `theorem_3_3_union` (Theorem `n:union`)
- `theorem_4_1_directions` (Theorem `n:directions`)
- `theorem_3_1_distinct_bridgeless_cubic` (Theorem `n:distinct`, Case 2, with Petersen as typed hypothesis)
-/

section Helpers

variable {V E C : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]

/-- Reusable one-loss matching completion: if `N` is a matching, `F = univ \ N`, and `cF`
is a proper list colouring of `F` such that every `m ∈ N` has `3 ≤ (L m).card` and loses
at most 1 colour of `L m` at each of its two endpoints, then `cF` extends to a proper
list colouring of all of `G`. -/
lemma complete_matching_of_one_loss (G : Multigraph V E) (L : E → Finset C)
    (N : Finset E) (hN : G.IsMatching N)
    (cF : E → C)
    (hcFL : ∀ e ∈ Finset.univ \ N, cF e ∈ L e)
    (hcFprop : G.IsProperColoringOn (Finset.univ \ N) cF)
    (hLN : ∀ m ∈ N, 3 ≤ (L m).card)
    (hloss : ∀ m ∈ N, ∀ v, G.Inc v m →
      ((G.incEdgesIn (Finset.univ \ N) v).image cF ∩ L m).card ≤ 1) :
    ∃ c : E → C, G.IsProperListColoring L c ∧ ∀ e ∈ Finset.univ \ N, c e = cF e := by
  classical
  let F := Finset.univ \ N
  have hpick : ∀ m ∈ N, ∃ x ∈ L m, ∀ v, G.Inc v m → ∀ e ∈ F, G.Inc v e → cF e ≠ x := by
    intro m hm
    obtain ⟨u, w, hend⟩ := G.exists_ends m
    have hu : G.Inc u m := by change u ∈ G.ends m; rw [hend]; simp
    have hw : G.Inc w m := by change w ∈ G.ends m; rw [hend]; simp
    let badU := (G.incEdgesIn F u).image cF ∩ L m
    let badW := (G.incEdgesIn F w).image cF ∩ L m
    have hbu : badU.card ≤ 1 := hloss m hm u hu
    have hbw : badW.card ≤ 1 := hloss m hm w hw
    have hbad_card : (badU ∪ badW).card ≤ 2 :=
      le_trans (Finset.card_union_le _ _) (by omega)
    have hrem : 0 < (L m \ (badU ∪ badW)).card := by
      have h1 := Finset.card_sdiff_add_card_inter (L m) (badU ∪ badW)
      have h2 : (L m ∩ (badU ∪ badW)).card ≤ (badU ∪ badW).card :=
        Finset.card_le_card Finset.inter_subset_right
      have h3 := hLN m hm
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hrem
    rw [Finset.mem_sdiff, Finset.mem_union] at hx
    refine ⟨x, hx.1, ?_⟩
    intro v hv e he hinc heq
    have hvw : v = u ∨ v = w := by
      have hmem : v ∈ s(u, w) := by rw [← hend]; exact hv
      exact Sym2.mem_iff.mp hmem
    rcases hvw with rfl | rfl
    · apply hx.2; left
      refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨e, Multigraph.mem_incEdgesIn.mpr ⟨he, hinc⟩, heq⟩, hx.1⟩
    · apply hx.2; right
      refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨e, Multigraph.mem_incEdgesIn.mpr ⟨he, hinc⟩, heq⟩, hx.1⟩
  let c : E → C := fun e =>
    if h : e ∈ N then Classical.choose (hpick e h) else cF e
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · intro e
    by_cases h : e ∈ N
    · simp only [c, dif_pos h]; exact (Classical.choose_spec (hpick e h)).1
    · simp only [c, dif_neg h]; exact hcFL e (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
  · intro v e₁ e₂ hne h₁ h₂
    by_cases hm₁ : e₁ ∈ N <;> by_cases hm₂ : e₂ ∈ N
    · exact absurd (hN v e₁ e₂ hm₁ hm₂ h₁ h₂) hne
    · simp only [c, dif_pos hm₁, dif_neg hm₂]
      exact ((Classical.choose_spec (hpick e₁ hm₁)).2 v h₁ e₂
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm₂⟩) h₂).symm
    · simp only [c, dif_neg hm₁, dif_pos hm₂]
      exact (Classical.choose_spec (hpick e₂ hm₂)).2 v h₂ e₁
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm₁⟩) h₁
    · simp only [c, dif_neg hm₁, dif_neg hm₂]
      exact hcFprop v e₁ e₂ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm₁⟩)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm₂⟩) hne h₁ h₂
  · intro e he
    have hnot : e ∉ N := (Finset.mem_sdiff.mp he).2
    simp [c, dif_neg hnot]

/-- Helper: if at vertex `v` in `F`, `G.degreeIn F v ≤ 2` and either `G.degreeIn F v ≤ 1`
or one of the incident edges of `F` at `v` carries a colour outside `P`, then at most 1
colour of `P` is used on `F` at `v`. -/
lemma one_loss_of_outside_color (G : Multigraph V E) (F : Finset E) (cF : E → C)
    (v : V) (P : Finset C)
    (hdeg : G.degreeIn F v ≤ 2)
    (hout : G.degreeIn F v ≤ 1 ∨ ∃ e ∈ F, G.Inc v e ∧ cF e ∉ P) :
    ((G.incEdgesIn F v).image cF ∩ P).card ≤ 1 := by
  rcases hout with h1 | ⟨e₀, he₀F, he₀inc, he₀out⟩
  · calc ((G.incEdgesIn F v).image cF ∩ P).card
        ≤ ((G.incEdgesIn F v).image cF).card := Finset.card_le_card Finset.inter_subset_left
      _ ≤ (G.incEdgesIn F v).card := Finset.card_image_le
      _ ≤ 1 := h1
  · have hmem0 : e₀ ∈ G.incEdgesIn F v := Multigraph.mem_incEdgesIn.mpr ⟨he₀F, he₀inc⟩
    have hsub : (G.incEdgesIn F v).image cF ∩ P ⊆ ((G.incEdgesIn F v).erase e₀).image cF := by
      intro x hx
      rw [Finset.mem_inter, Finset.mem_image] at hx
      obtain ⟨⟨e, he, rfl⟩, hxP⟩ := hx
      refine Finset.mem_image.mpr ⟨e, Finset.mem_erase.mpr ⟨?_, he⟩, rfl⟩
      intro heq; subst heq; exact he₀out hxP
    have herase : ((G.incEdgesIn F v).erase e₀).card ≤ 1 := by
      have h1 := Finset.card_erase_of_mem hmem0
      unfold Multigraph.degreeIn at hdeg
      omega
    calc ((G.incEdgesIn F v).image cF ∩ P).card
        ≤ (((G.incEdgesIn F v).erase e₀).image cF).card := Finset.card_le_card hsub
      _ ≤ ((G.incEdgesIn F v).erase e₀).card := Finset.card_image_le
      _ ≤ 1 := herase

/-- Helper: in a `DirectedComponent`, every edge `es[i]` has its two endpoints in `vs`. -/
lemma DirectedComponent.inc_iff_endpoints {G : Multigraph V E} {F : Finset E}
    (D : DirectedComponent G F) (i : ℕ) (hi : i < D.es.length) (v : V) :
    G.Inc v (D.es[i]'hi) ↔
      v = D.vs[i]'(by cases hc : D.isCycle <;> have := D.len_spec <;> simp [hc] at this ⊢ <;> omega) ∨
      v = D.vs[if D.isCycle then (i + 1) % D.es.length else i + 1]'(by
        cases hc : D.isCycle <;> have := D.len_spec <;> simp [hc] at this ⊢
        · omega
        · rw [this.1]; exact Nat.mod_lt _ (by omega)) := by
  change v ∈ G.ends (D.es[i]'hi) ↔ _
  rw [D.ends_spec i hi, Sym2.mem_iff]

/-- Helper: in a `DirectedComponent`, two distinct edges `es[i]` and `es[j]` share a vertex
iff they are consecutive along the path or cycle. -/
lemma DirectedComponent.adj_edges_consecutive {G : Multigraph V E} {F : Finset E}
    (D : DirectedComponent G F) (i j : ℕ) (hi : i < D.es.length) (hj : j < D.es.length)
    (hij : i ≠ j) (v : V) (hvi : G.Inc v (D.es[i]'hi)) (hvj : G.Inc v (D.es[j]'hj)) :
    (D.isCycle = false ∧ (j = i + 1 ∨ i = j + 1)) ∨
    (D.isCycle = true ∧ (j = (i + 1) % D.es.length ∨ i = (j + 1) % D.es.length)) := by
  rw [D.inc_iff_endpoints i hi] at hvi
  rw [D.inc_iff_endpoints j hj] at hvj
  have hinj := List.nodup_iff_injective_getElem.mp D.vs_nodup
  have hlen := D.len_spec
  cases hcyc : D.isCycle
  · left; refine ⟨rfl, ?_⟩
    simp only [hcyc, Bool.false_eq_true, ↓reduceIte] at hvi hvj hlen
    rcases hvi with rfl | rfl <;> rcases hvj with h | h
    · have := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) h; simp at this; omega
    · have := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) h; simp at this; omega
    · have := hinj (a₁ := ⟨i + 1, by omega⟩) (a₂ := ⟨j, by omega⟩) h; simp at this; omega
    · have := hinj (a₁ := ⟨i + 1, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) h; simp at this; omega
  · right; refine ⟨rfl, ?_⟩
    simp only [hcyc, ↓reduceIte] at hvi hvj hlen
    rcases hvi with rfl | rfl <;> rcases hvj with h | h
    · have := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) h; simp at this; omega
    · have := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨(j + 1) % D.es.length, by rw [hlen.1]; exact Nat.mod_lt _ (by omega)⟩) h
      simp at this; exact Or.inr this
    · have := hinj (a₁ := ⟨(i + 1) % D.es.length, by rw [hlen.1]; exact Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨j, by omega⟩) h
      simp at this; exact Or.inl this.symm
    · have := hinj (a₁ := ⟨(i + 1) % D.es.length, by rw [hlen.1]; exact Nat.mod_lt _ (by omega)⟩)
        (a₂ := ⟨(j + 1) % D.es.length, by rw [hlen.1]; exact Nat.mod_lt _ (by omega)⟩) h
      simp at this
      -- `(i + 1) % m = (j + 1) % m` with `i, j < m` implies `i = j`!
      by_cases hi1 : i + 1 = D.es.length <;> by_cases hj1 : j + 1 = D.es.length
      · omega
      · rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt (by omega : j + 1 < D.es.length)] at this; omega
      · rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt (by omega : i + 1 < D.es.length)] at this; omega
      · rw [Nat.mod_eq_of_lt (by omega : i + 1 < D.es.length),
            Nat.mod_eq_of_lt (by omega : j + 1 < D.es.length)] at this; omega

/-- Glue per-component proper list colourings on a vertex-disjoint decomposition `cs` of `F`
into a single proper colouring on `F`. -/
lemma glue_component_colorings (G : Multigraph V E) (F : Finset E)
    (cs : List (DirectedComponent G F))
    (hcov : ∀ e ∈ F, ∃ D ∈ cs, e ∈ D.es)
    (hdisj : ∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
      ∀ v, v ∈ (cs[i]'hi).vs → v ∉ (cs[j]'hj).vs)
    (L : E → Finset C)
    (hLne : ∀ e, (L e).Nonempty)
    (cComp : ∀ (D : DirectedComponent G F), D ∈ cs → Fin D.es.length → C)
    (hL : ∀ D hD i, cComp D hD i ∈ L (D.es[i.1]'i.2))
    (hpropPath : ∀ D hD, D.isCycle = false → ∀ i (hi : i + 1 < D.es.length),
      cComp D hD ⟨i, by omega⟩ ≠ cComp D hD ⟨i + 1, hi⟩)
    (hpropCyc : ∀ D hD, D.isCycle = true → ∀ (hn : 2 ≤ D.es.length) (i : Fin D.es.length),
      cComp D hD i ≠ cComp D hD (cycNext hn i)) :
    ∃ cF : E → C,
      (∀ e ∈ F, cF e ∈ L e) ∧
      G.IsProperColoringOn F cF ∧
      (∀ D hD i (hi : i < D.es.length), cF (D.es[i]'hi) = cComp D hD ⟨i, hi⟩) := by
  classical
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
    have hinc2 : G.Inc ((cs[k₁]'hk₁).vs[i₁]'hbound) ((cs[k₂]'hk₂).es[i₂]'hi₂) := by
      rw [heq]; exact hinc1
    rw [(cs[k₂]'hk₂).inc_iff_endpoints] at hinc2
    have hv₂ : (cs[k₁]'hk₁).vs[i₁]'hbound ∈ (cs[k₂]'hk₂).vs := by
      rcases hinc2 with h | h <;> rw [h] <;> exact List.getElem_mem _
    exact hdisj k₁ k₂ hk₁ hk₂ hne _ (List.getElem_mem hbound) hv₂
  have hloc : ∀ e, e ∈ F → ∃ (k : Fin cs.length) (i : Fin (cs[k.1]'k.2).es.length),
      (cs[k.1]'k.2).es[i.1]'i.2 = e := by
    intro e he
    obtain ⟨D, hD, heD⟩ := hcov e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hD
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem heD
    exact ⟨⟨k, hk⟩, ⟨i, hi⟩, heq⟩
  have hcomp_eq : ∀ (k₁ k₂ : Fin cs.length) (i₁ : Fin (cs[k₁.1]'k₁.2).es.length)
      (i₂ : Fin (cs[k₂.1]'k₂.2).es.length),
      (cs[k₁.1]'k₁.2).es[i₁.1]'i₁.2 = (cs[k₂.1]'k₂.2).es[i₂.1]'i₂.2 →
      cComp (cs[k₁.1]'k₁.2) (List.getElem_mem _) i₁ = cComp (cs[k₂.1]'k₂.2) (List.getElem_mem _) i₂ := by
    intro k₁ k₂ i₁ i₂ hspec
    have hk_eq : k₁ = k₂ := Fin.ext (huniq k₁.1 k₂.1 k₁.2 k₂.2 ((cs[k₁.1]'k₁.2).es[i₁.1]'i₁.2)
      (List.getElem_mem _) (by rw [hspec]; exact List.getElem_mem _))
    subst hk_eq
    have hi_eq : i₁ = i₂ :=
      (List.nodup_iff_injective_getElem.mp (cs[k₁.1]'k₁.2).es_nodup) (a₁ := i₁) (a₂ := i₂) hspec
    subst hi_eq; rfl
  let cF : E → C := fun e =>
    if h : e ∈ F then
      let k := Classical.choose (hloc e h)
      let i := Classical.choose (Classical.choose_spec (hloc e h))
      cComp (cs[k.1]'k.2) (List.getElem_mem _) i
    else Classical.choose (hLne e)
  have hcF_at : ∀ (k : Fin cs.length) (i : Fin (cs[k.1]'k.2).es.length),
      cF ((cs[k.1]'k.2).es[i.1]'i.2) = cComp (cs[k.1]'k.2) (List.getElem_mem _) i := by
    intro k i
    have heF : (cs[k.1]'k.2).es[i.1]'i.2 ∈ F := (cs[k.1]'k.2).es_subset _ (List.getElem_mem _)
    simp only [cF, dif_pos heF]
    exact hcomp_eq _ k _ i (Classical.choose_spec (Classical.choose_spec (hloc _ heF)))
  refine ⟨cF, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨k, i, hki⟩ := hloc e he
    rw [← hki, hcF_at k i]
    exact hL _ (List.getElem_mem _) i
  · intro v e₁ e₂ he₁ he₂ hne hinc₁ hinc₂
    obtain ⟨k₁, i₁, rfl⟩ := hloc e₁ he₁
    obtain ⟨k₂, i₂, rfl⟩ := hloc e₂ he₂
    have hv₁ : v ∈ (cs[k₁.1]'k₁.2).vs := by
      rw [(cs[k₁.1]'k₁.2).inc_iff_endpoints] at hinc₁
      rcases hinc₁ with rfl | rfl <;> exact List.getElem_mem _
    have hv₂ : v ∈ (cs[k₂.1]'k₂.2).vs := by
      rw [(cs[k₂.1]'k₂.2).inc_iff_endpoints] at hinc₂
      rcases hinc₂ with rfl | rfl <;> exact List.getElem_mem _
    have hk_eq : k₁ = k₂ := by
      ext; by_contra hkne
      exact hdisj k₁.1 k₂.1 k₁.2 k₂.2 hkne v hv₁ hv₂
    subst hk_eq
    have hi_ne : i₁.1 ≠ i₂.1 := by
      intro h; apply hne; congr 1
    rw [hcF_at k₁ i₁, hcF_at k₁ i₂]
    have hadj := (cs[k₁.1]'k₁.2).adj_edges_consecutive i₁.1 i₂.1 i₁.2 i₂.2 hi_ne v hinc₁ hinc₂
    rcases hadj with ⟨hcyc, h2 | h2⟩ | ⟨hcyc, h2 | h2⟩
    · have hi2 : i₂ = ⟨i₁.1 + 1, by omega⟩ := Fin.ext h2
      rw [hi2]; exact hpropPath _ (List.getElem_mem _) hcyc i₁.1 (by omega)
    · have hi1 : i₁ = ⟨i₂.1 + 1, by omega⟩ := Fin.ext h2
      rw [hi1]; exact (hpropPath _ (List.getElem_mem _) hcyc i₂.1 (by omega)).symm
    · have hn : 2 ≤ (cs[k₁.1]'k₁.2).es.length := by
        have := (cs[k₁.1]'k₁.2).len_spec; simp [hcyc] at this; exact this.2
      have hi2 : i₂ = cycNext hn i₁ := Fin.ext h2
      rw [hi2]; exact hpropCyc _ (List.getElem_mem _) hcyc hn i₁
    · have hn : 2 ≤ (cs[k₁.1]'k₁.2).es.length := by
        have := (cs[k₁.1]'k₁.2).len_spec; simp [hcyc] at this; exact this.2
      have hi1 : i₁ = cycNext hn i₂ := Fin.ext h2
      rw [hi1]; exact (hpropCyc _ (List.getElem_mem _) hcyc hn i₂).symm
  · intro D hD i hi
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hD
    exact hcF_at ⟨k, hk⟩ ⟨i, hi⟩

/-- Helper: an even cycle with lists of size ≥ 2 is always properly list-colourable. -/
lemma even_cycle_two_lists_exists (n : ℕ) (hn : 2 ≤ n) (heven : n % 2 = 0)
    (L : Fin n → Finset C) (hL : ∀ i, 2 ≤ (L i).card) :
    ∃ c : Fin n → C, (∀ i, c i ∈ L i) ∧ (∀ i : Fin n, c i ≠ c (cycNext hn i)) := by
  classical
  -- Trim each list to a 2-element subset `P i ⊆ L i`.
  have htrim : ∀ i : Fin n, ∃ P : Finset C, P ⊆ L i ∧ P.card = 2 :=
    fun i => Finset.exists_subset_card_eq (hL i)
  let P : Fin n → Finset C := fun i => Classical.choose (htrim i)
  have hPsub : ∀ i, P i ⊆ L i := fun i => (Classical.choose_spec (htrim i)).1
  have hPcard : ∀ i, (P i).card = 2 := fun i => (Classical.choose_spec (htrim i)).2
  by_cases hall : ∀ i j : Fin n, P i = P j
  · -- All pairs equal `{a, b}`: alternate!
    obtain ⟨a, b, hab, hP0⟩ := Finset.card_eq_two.mp (hPcard ⟨0, by omega⟩)
    let c : Fin n → C := fun i => if i.1 % 2 = 0 then a else b
    refine ⟨c, ?_, ?_⟩
    · intro i
      apply hPsub i
      rw [hall i ⟨0, by omega⟩, hP0]
      simp only [c]; split_ifs <;> simp
    · intro i
      have hnext_par : (cycNext hn i).1 % 2 ≠ i.1 % 2 := by
        simp only [cycNext]
        by_cases hlast : i.1 + 1 = n
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < n)]; omega
      simp only [c]
      by_cases hi : i.1 % 2 = 0
      · have hni : (cycNext hn i).1 % 2 ≠ 0 := by omega
        rw [if_pos hi, if_neg hni]; exact hab
      · have hni : (cycNext hn i).1 % 2 = 0 := by omega
        rw [if_neg hi, if_pos hni]; exact hab.symm
  · -- Some adjacent pairs differ: find `k` with `P (cycPrev hn k) ≠ P k`, pick `a ∈ P k \ P (cycPrev hn k)`,
    -- and walk greedily around the cycle starting at `k`!
    push Not at hall
    obtain ⟨i₀, j₀, hij⟩ := hall
    have hex : ∃ k : Fin n, P (cycPrev hn k) ≠ P k := by
      by_contra hno; push Not at hno
      have hstep : ∀ m (hm : m < n), P ⟨m, hm⟩ = P ⟨0, by omega⟩ := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ t iht =>
            intro ht
            have hp : cycPrev hn ⟨t + 1, ht⟩ = ⟨t, by omega⟩ := by
              ext; simp only [cycPrev]
              have h1 : t + 1 + n - 1 = t + n := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t < n)]
            have heq := hno ⟨t + 1, ht⟩
            rw [hp] at heq; rw [← heq, iht (by omega)]
      exact hij ((hstep i₀.1 i₀.2).trans (hstep j₀.1 j₀.2).symm)
    obtain ⟨k, hk⟩ := hex
    have hdiff : (P k \ P (cycPrev hn k)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hk (Finset.eq_of_subset_of_card_le hempty (by rw [hPcard, hPcard])).symm
    obtain ⟨a, ha⟩ := hdiff
    rw [Finset.mem_sdiff] at ha
    let rot : Fin n → Fin n := fun j => ⟨(k.1 + j.1) % n, Nat.mod_lt _ (by omega)⟩
    let unrot : Fin n → Fin n := fun i => ⟨(i.1 + n - k.1) % n, Nat.mod_lt _ (by omega)⟩
    have hrot_unrot : ∀ i, rot (unrot i) = i := by
      intro i; ext; simp only [rot, unrot]
      have h1 : k.1 + (i.1 + n - k.1) % n ≡ k.1 + (i.1 + n - k.1) [MOD n] :=
        Nat.ModEq.add_left k.1 (Nat.mod_modEq _ _)
      have h2 : k.1 + (i.1 + n - k.1) = i.1 + n := by omega
      rw [Nat.ModEq] at h1; rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hunrot_rot : ∀ j, unrot (rot j) = j := by
      intro j; ext; simp only [rot, unrot]
      have h1 : (k.1 + j.1) % n + n - k.1 = (k.1 + j.1) % n + (n - k.1) := by omega
      rw [h1]
      have h2 : (k.1 + j.1) % n + (n - k.1) ≡ (k.1 + j.1) + (n - k.1) [MOD n] :=
        Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
      have h3 : k.1 + j.1 + (n - k.1) = j.1 + n := by omega
      rw [Nat.ModEq] at h2; rw [h2, h3, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    have hrot_next : ∀ j, rot (cycNext hn j) = cycNext hn (rot j) := by
      intro j; ext; simp only [rot, cycNext]
      have h1 : k.1 + (j.1 + 1) % n ≡ k.1 + (j.1 + 1) [MOD n] :=
        Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
      have h2 : (k.1 + j.1) % n + 1 ≡ (k.1 + j.1) + 1 [MOD n] :=
        Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
      rw [Nat.ModEq] at h1 h2; rw [h1, h2]; ring_nf
    have hrot0 : rot ⟨0, by omega⟩ = k := by ext; simp [rot, Nat.mod_eq_of_lt k.2]
    have hrot_last : rot ⟨n - 1, by omega⟩ = cycPrev hn k := by
      have hp : cycNext hn ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
        ext; simp only [cycNext]
        have : n - 1 + 1 = n := by omega
        rw [this, Nat.mod_self]
      have := hrot_next ⟨n - 1, by omega⟩
      rw [hp, hrot0] at this
      have := congrArg (cycPrev hn) this
      simpa [cycPrev_next] using this.symm
    let P' : Fin n → Finset C := fun j => P (rot j)
    let req' : Fin n → C := fun j =>
      if j.1 = 0 then a else Classical.choose (Finset.card_pos.mp (by rw [hPcard (rot j)]; omega))
    have hreq' : ∀ j, req' j ∈ P' j := by
      intro j; simp only [req']
      split_ifs with hj0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [this]; simp only [P', hrot0]; exact ha.1
      · exact Classical.choose_spec (Finset.card_pos.mp (by rw [hPcard (rot j)]; omega))
    obtain ⟨c', hc'P, hc'prop, hc'0, _⟩ :=
      path_runs_exists n P' req' (fun j => by rw [hPcard (rot j)]) hreq'
    refine ⟨fun i => c' (unrot i), ?_, ?_⟩
    · intro i
      have hmem := hc'P (unrot i)
      simp only [P', hrot_unrot] at hmem
      exact hPsub i hmem
    · intro i
      dsimp only
      have h1 : unrot (cycNext hn i) = cycNext hn (unrot i) := by
        apply Function.LeftInverse.injective hunrot_rot
        rw [hrot_unrot, hrot_next, hrot_unrot]
      rw [h1]
      by_cases hlast : (unrot i).1 + 1 = n
      · have hu : unrot i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hnu : cycNext hn (unrot i) = ⟨0, by omega⟩ := by ext; simp [cycNext, hlast]
        rw [congrArg c' hu, congrArg c' hnu, hc'0 (by omega)]
        simp only [req', ↓reduceIte]
        intro heq
        have hmem := hc'P ⟨n - 1, by omega⟩
        simp only [P', hrot_last, heq] at hmem
        exact ha.2 hmem
      · have hlt : (unrot i).1 + 1 < n := by omega
        have hnu : cycNext hn (unrot i) = ⟨(unrot i).1 + 1, hlt⟩ := by
          ext; simp [cycNext, Nat.mod_eq_of_lt hlt]
        rw [hnu]
        exact hc'prop (unrot i).1 hlt

/-- Helper: given a proper colouring of `F` constructed via `path_runs_exists` / `cycle_runs_exists`
with a requested colour `req` at each vertex of degree 2 in `F`, every vertex `v` of degree 2 in `F`
sees its requested colour on one of its two incident edges of `F`. -/
lemma component_runs_color (G : Multigraph V E) (F : Finset E)
    (cs : List (DirectedComponent G F))
    (hcov : ∀ e ∈ F, ∃ D ∈ cs, e ∈ D.es)
    (hdisj : ∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
      ∀ v, v ∈ (cs[i]'hi).vs → v ∉ (cs[j]'hj).vs)
    (L : E → Finset C) (hL : ∀ e ∈ F, 3 ≤ (L e).card) (hLne : ∀ e, (L e).Nonempty)
    (req : ∀ D ∈ cs, Fin D.es.length → C)
    (hreqL : ∀ D hD i, req D hD i ∈ L (D.es[i.1]'i.2))
    (hodd : ∀ D hD, D.isCycle = true → D.es.length % 2 = 0 ∨ ∃ i j, req D hD i ≠ req D hD j) :
    ∃ cF : E → C,
      (∀ e ∈ F, cF e ∈ L e) ∧
      G.IsProperColoringOn F cF ∧
      (∀ D hD (i : Fin D.es.length),
        (D.isCycle = false → i.1 = 0 → cF (D.es[i.1]'i.2) = req D hD i) ∧
        (D.isCycle = false → ∀ (hpos : 0 < i.1),
          cF (D.es[i.1 - 1]'(by omega)) = req D hD i ∨ cF (D.es[i.1]'i.2) = req D hD i) ∧
        (∀ (hc : D.isCycle = true) (hn : 2 ≤ D.es.length),
          cF (D.es[(cycPrev hn i).1]'(cycPrev hn i).2) = req D hD i ∨
          cF (D.es[i.1]'i.2) = req D hD i)) := by
  classical
  have hcomp : ∀ (D : DirectedComponent G F) (hD : D ∈ cs),
      ∃ cD : Fin D.es.length → C,
        (∀ i, cD i ∈ L (D.es[i.1]'i.2)) ∧
        (D.isCycle = false → ∀ i (hi : i + 1 < D.es.length), cD ⟨i, by omega⟩ ≠ cD ⟨i + 1, hi⟩) ∧
        (D.isCycle = true → ∀ (hn : 2 ≤ D.es.length) (i : Fin D.es.length), cD i ≠ cD (cycNext hn i)) ∧
        (D.isCycle = false → ∀ (h0 : 0 < D.es.length), cD ⟨0, h0⟩ = req D hD ⟨0, h0⟩) ∧
        (D.isCycle = false → ∀ i (hi : i + 1 < D.es.length),
          cD ⟨i, by omega⟩ = req D hD ⟨i + 1, hi⟩ ∨ cD ⟨i + 1, hi⟩ = req D hD ⟨i + 1, hi⟩) ∧
        (D.isCycle = true → ∀ (hn : 2 ≤ D.es.length) (i : Fin D.es.length),
          cD (cycPrev hn i) = req D hD i ∨ cD i = req D hD i) := by
    intro D hD
    by_cases hcyc : D.isCycle = true
    · have hn0 : 2 ≤ D.es.length := by have := D.len_spec; simp [hcyc] at this; exact this.2
      obtain ⟨cD, hcL, hcprop, hcreq⟩ := cycle_runs_exists D.es.length hn0
        (fun i => L (D.es[i.1]'i.2)) (req D hD)
        (fun i => hL _ (D.es_subset _ (List.getElem_mem _)))
        (fun i => hreqL D hD i)
        (hodd D hD hcyc)
      exact ⟨cD, hcL, fun h => by simp [hcyc] at h, fun _ _ => hcprop,
        fun h => by simp [hcyc] at h, fun h => by simp [hcyc] at h, fun _ _ => hcreq⟩
    · have hcycf : D.isCycle = false := by cases h : D.isCycle <;> simp_all
      obtain ⟨cD, hcL, hcprop, hc0, hcreq⟩ := path_runs_exists D.es.length
        (fun i => L (D.es[i.1]'i.2)) (req D hD)
        (fun i => le_trans (by decide : 2 ≤ 3) (hL _ (D.es_subset _ (List.getElem_mem _))))
        (fun i => hreqL D hD i)
      exact ⟨cD, hcL, fun _ => hcprop, fun h => by simp [hcycf] at h,
        fun _ => hc0, fun _ => hcreq, fun h => by simp [hcycf] at h⟩
  let cComp : ∀ (D : DirectedComponent G F), D ∈ cs → Fin D.es.length → C :=
    fun D hD => Classical.choose (hcomp D hD)
  obtain ⟨cF, hcFL, hcFprop, hcF_at⟩ := glue_component_colorings G F cs hcov hdisj L hLne cComp
    (fun D hD => (Classical.choose_spec (hcomp D hD)).1)
    (fun D hD => (Classical.choose_spec (hcomp D hD)).2.1)
    (fun D hD => (Classical.choose_spec (hcomp D hD)).2.2.1)
  refine ⟨cF, hcFL, hcFprop, ?_⟩
  intro D hD i
  have hspec := Classical.choose_spec (hcomp D hD)
  refine ⟨?_, ?_, ?_⟩
  · intro hpath hi0
    have hfin : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hcF_at D hD i.1 i.2]
    simpa [hfin] using hspec.2.2.2.1 hpath (by omega)
  · intro hpath hpos
    rw [hcF_at D hD (i.1 - 1) (by omega), hcF_at D hD i.1 i.2]
    have h := hspec.2.2.2.2.1 hpath (i.1 - 1) (by omega)
    have hfin : (⟨i.1 - 1 + 1, by omega⟩ : Fin D.es.length) = i := Fin.ext (by dsimp; omega)
    simpa [hfin] using h
  · intro hcyc hn
    rw [hcF_at D hD (cycPrev hn i).1 (cycPrev hn i).2, hcF_at D hD i.1 i.2]
    exact hspec.2.2.2.2.2 hcyc hn i

/-- Helper: in a `DirectedComponent`, every vertex `v ∈ D.vs` with `G.degreeIn F v = 2`
corresponds to an edge departure index `i : Fin D.es.length` (with `i.1 > 0` if `D` is a path). -/
lemma DirectedComponent.deg_two_at_index {G : Multigraph V E} {F : Finset E}
    (D : DirectedComponent G F) (v : V) (hv : v ∈ D.vs) (hdeg2 : G.degreeIn F v = 2) :
    ∃ (i : Fin D.es.length),
      v = D.vs[i.1]'(by cases hc : D.isCycle <;> have := D.len_spec <;> simp [hc] at this ⊢ <;> omega) ∧
      (D.isCycle = false → 0 < i.1) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have hlen := D.len_spec
  by_cases hcyc : D.isCycle = true
  · simp only [hcyc, ↓reduceIte] at hlen
    exact ⟨⟨j, by omega⟩, rfl, fun h => by simp [hcyc] at h⟩
  · have hcycf : D.isCycle = false := by cases h : D.isCycle <;> simp_all
    simp only [hcycf, Bool.false_eq_true, ↓reduceIte] at hlen
    have hj_ne0 : j ≠ 0 := by
      intro hj0; subst hj0
      -- Only `D.es[0]` is incident to `D.vs[0]` in `D.es`!
      have hsub : G.incEdgesIn F (D.vs[0]'hj) ⊆ {D.es[0]'(List.length_pos_of_ne_nil D.es_ne_nil)} := by
        intro e he
        rw [Multigraph.mem_incEdgesIn] at he
        have heD : e ∈ D.es := D.closed_in_F _ (List.getElem_mem hj) e he.1 he.2
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem heD
        have hinc := he.2
        rw [D.inc_iff_endpoints k hk] at hinc
        simp only [hcycf, Bool.false_eq_true, ↓reduceIte] at hinc
        have hinj := List.nodup_iff_injective_getElem.mp D.vs_nodup
        rcases hinc with h | h
        · have hk0 := hinj (a₁ := ⟨0, hj⟩) (a₂ := ⟨k, by omega⟩) h
          simp at hk0; subst hk0; simp
        · have hk0 := hinj (a₁ := ⟨0, hj⟩) (a₂ := ⟨k + 1, by omega⟩) h
          simp at hk0
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hcard
      unfold Multigraph.degreeIn at hdeg2; omega
    have hj_nelast : j ≠ D.es.length := by
      intro hjl; subst hjl
      have hpos := List.length_pos_of_ne_nil D.es_ne_nil
      have hsub : G.incEdgesIn F (D.vs[D.es.length]'hj) ⊆ {D.es[D.es.length - 1]'(by omega)} := by
        intro e he
        rw [Multigraph.mem_incEdgesIn] at he
        have heD : e ∈ D.es := D.closed_in_F _ (List.getElem_mem hj) e he.1 he.2
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem heD
        have hinc := he.2
        rw [D.inc_iff_endpoints k hk] at hinc
        simp only [hcycf, Bool.false_eq_true, ↓reduceIte] at hinc
        have hinj := List.nodup_iff_injective_getElem.mp D.vs_nodup
        rcases hinc with h | h
        · have hkeq := hinj (a₁ := ⟨D.es.length, hj⟩) (a₂ := ⟨k, by omega⟩) h
          simp at hkeq; omega
        · have hkeq := hinj (a₁ := ⟨D.es.length, hj⟩) (a₂ := ⟨k + 1, by omega⟩) h
          simp at hkeq
          have : k = D.es.length - 1 := by omega
          subst this; simp
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hcard
      unfold Multigraph.degreeIn at hdeg2; omega
    exact ⟨⟨j, by omega⟩, rfl, fun _ => Nat.pos_of_ne_zero hj_ne0⟩

end Helpers

/-!
## Theorem 3.1 (`n:distinct`, Case 1) and Theorem 3.3 (`n:union`)
-/

section DistinctAndUnion

variable {V E C : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]

/-- Helper: any cycle component whose edges are properly 2-coloured with `{a, b}` has even length. -/
lemma cycle_even_of_two_colors {α : Type*} [DecidableEq α]
    (G : Multigraph V E) (F : Finset E) (col : E → α) (a b : α)
    (hprop : G.IsProperColoringOn F col)
    (hvals : ∀ e ∈ F, col e = a ∨ col e = b)
    (D : DirectedComponent G F) (hcyc : D.isCycle = true) :
    D.es.length % 2 = 0 := by
  have hlen := D.len_spec; simp only [hcyc, ↓reduceIte] at hlen
  have hstep : ∀ i (hi : i < D.es.length),
      col (D.es[i]'hi) ≠ col (D.es[(i + 1) % D.es.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    have hne_i : i ≠ (i + 1) % D.es.length := by
      by_cases hlast : i + 1 = D.es.length
      · rw [hlast, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega : i + 1 < D.es.length)]; omega
    have hne_e : D.es[i]'hi ≠ D.es[(i + 1) % D.es.length]'(Nat.mod_lt _ (by omega)) := by
      intro heq
      have hinj := (List.nodup_iff_injective_getElem.mp D.es_nodup)
        (a₁ := ⟨i, hi⟩) (a₂ := ⟨(i + 1) % D.es.length, Nat.mod_lt _ (by omega)⟩) heq
      simp at hinj; exact hne_i hinj
    let w := D.vs[(i + 1) % D.es.length]'(by rw [hlen.1]; exact Nat.mod_lt _ (by omega))
    have hinc1 : G.Inc w (D.es[i]'hi) := by rw [D.inc_iff_endpoints i hi]; simp [hcyc, w]
    have hinc2 : G.Inc w (D.es[(i + 1) % D.es.length]'(Nat.mod_lt _ (by omega))) := by
      rw [D.inc_iff_endpoints]; simp [hcyc, w]
    exact hprop w _ _ (D.es_subset _ (List.getElem_mem _)) (D.es_subset _ (List.getElem_mem _)) hne_e hinc1 hinc2
  have halt : ∀ i (hi : i < D.es.length),
      col (D.es[i]'hi) = if i % 2 = 0 then col (D.es[0]'(by omega))
        else (if col (D.es[0]'(by omega)) = a then b else a) := by
    intro i; induction i with
    | zero => intro _; simp
    | succ t iht =>
        intro ht
        have hs := hstep t (by omega)
        simp only [Nat.mod_eq_of_lt ht] at hs
        have hp := iht (by omega)
        have h0 := hvals _ (D.es_subset _ (List.getElem_mem (by omega : 0 < D.es.length)))
        have h1 := hvals _ (D.es_subset _ (List.getElem_mem ht))
        rw [hp] at hs
        by_cases hpar : t % 2 = 0
        · have hpar1 : (t + 1) % 2 ≠ 0 := by omega
          simp only [hpar, hpar1, ↓reduceIte] at hs ⊢
          rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
          · exact absurd (h0.trans h1.symm) hs
          · simp [h0, h1]
          · by_cases hab : b = a
            · exact absurd (h0.trans (hab.trans h1.symm)) hs
            · simp [h0, h1, hab]
          · exact absurd (h0.trans h1.symm) hs
        · have hpar1 : (t + 1) % 2 = 0 := by omega
          simp only [hpar, hpar1, ↓reduceIte] at hs ⊢
          rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
          · exact h1.trans h0.symm
          · simp only [h0, ↓reduceIte] at hs; exact absurd h1.symm hs
          · by_cases hab : b = a
            · rw [h1, h0, hab]
            · simp only [h0, hab, ↓reduceIte] at hs; exact absurd h1.symm hs
          · exact h1.trans h0.symm
  have hwrap := hstep (D.es.length - 1) (by omega)
  have hmod : (D.es.length - 1 + 1) % D.es.length = 0 := by
    have : D.es.length - 1 + 1 = D.es.length := by omega
    rw [this, Nat.mod_self]
  simp only [hmod] at hwrap
  rw [halt (D.es.length - 1) (by omega)] at hwrap
  by_contra hodd
  have hrem : (D.es.length - 1) % 2 = 0 := by omega
  simp [hrem] at hwrap

/-- Theorem 3.1 (`n:distinct`, Case 1): In any finite loopless 3-edge-colourable multigraph,
lists of size 3 that differ on any two distinct incident edges suffice. -/
theorem theorem_3_1_distinct_three_colorable (G : Multigraph V E) (L : E → Finset C)
    (hL : ∀ e, (L e).card = 3)
    (hdist : G.DistinctIncidentLists L)
    (h3col : G.IsKColorable 3) :
    G.ListsSuffice L := by
  classical
  obtain ⟨col, hcol⟩ := h3col
  let N : Finset E := Finset.univ.filter (fun e => col e = 0)
  let F : Finset E := Finset.univ \ N
  have hN : G.IsMatching N := by
    intro v e₁ e₂ h₁ h₂ hi₁ hi₂
    by_contra hne
    have c1 : col e₁ = 0 := (Finset.mem_filter.mp h₁).2
    have c2 : col e₂ = 0 := (Finset.mem_filter.mp h₂).2
    exact hcol v e₁ e₂ hne hi₁ hi₂ (c1.trans c2.symm)
  have hM1 : G.IsMatching (Finset.univ.filter (fun e => col e = 1)) := by
    intro v e₁ e₂ h₁ h₂ hi₁ hi₂; by_contra hne
    exact hcol v e₁ e₂ hne hi₁ hi₂ ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
  have hM2 : G.IsMatching (Finset.univ.filter (fun e => col e = 2)) := by
    intro v e₁ e₂ h₁ h₂ hi₁ hi₂; by_contra hne
    exact hcol v e₁ e₂ hne hi₁ hi₂ ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
  have hFeq : F = Finset.univ.filter (fun e => col e = 1) ∪ Finset.univ.filter (fun e => col e = 2) := by
    ext e; simp only [F, N, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, Finset.mem_union, true_and]
    generalize col e = x; fin_cases x <;> simp
  have hdegF : ∀ v, G.degreeIn F v ≤ 2 := by
    intro v; rw [hFeq]; exact Multigraph.isMatching_union_deg_le_two hM1 hM2 v
  have hcycEven : ∀ (D : DirectedComponent G F), D.isCycle = true → D.es.length % 2 = 0 :=
    cycle_even_of_two_colors G F col 1 2
      (fun v e₁ e₂ _ _ => hcol v e₁ e₂)
      (fun e he => by
        have hmem : e ∈ Finset.univ.filter (fun e => col e = 1) ∪ Finset.univ.filter (fun e => col e = 2) := hFeq ▸ he
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem)
  obtain ⟨cs, hcov, hdisj⟩ := maxDegTwo_decomp G F hdegF
  have hLne : ∀ e, (L e).Nonempty := fun e => Finset.card_pos.mp (by rw [hL e]; omega)
  -- At each departure `e = D.es[i]` from `u = D.vs[i]`, request a colour in `L e \ L m` if `u` meets `m ∈ N`.
  have hreq_ex : ∀ (D : DirectedComponent G F), D ∈ cs → ∀ (i : Fin D.es.length),
      ∃ x ∈ L (D.es[i.1]'i.2), ∀ m ∈ N,
        G.Inc (D.vs[i.1]'(by cases hc : D.isCycle <;> have := D.len_spec <;> simp [hc] at this ⊢ <;> omega)) m →
        x ∉ L m := by
    intro D _ i
    let u := D.vs[i.1]'(by cases hc : D.isCycle <;> have := D.len_spec <;> simp [hc] at this ⊢ <;> omega)
    let e := D.es[i.1]'i.2
    by_cases hm : ∃ m ∈ N, G.Inc u m
    · obtain ⟨m, hmN, hmu⟩ := hm
      have hne_em : e ≠ m := fun heq => (Finset.mem_sdiff.mp (D.es_subset e (List.getElem_mem i.2))).2 (heq ▸ hmN)
      have hinc_eu : G.Inc u e := by rw [D.inc_iff_endpoints]; exact Or.inl rfl
      have hdiff_L : L e ≠ L m := hdist u e m hne_em hinc_eu hmu
      have hne_sdiff : (L e \ L m).Nonempty := by
        by_contra hmt
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hmt
        exact hdiff_L (Finset.eq_of_subset_of_card_le hmt (by rw [hL e, hL m]))
      obtain ⟨x, hx⟩ := hne_sdiff
      rw [Finset.mem_sdiff] at hx
      refine ⟨x, hx.1, fun m' hm'N hm'u => ?_⟩
      have : m' = m := hN u m' m hm'N hmN hm'u hmu
      subst this; exact hx.2
    · obtain ⟨x, hx⟩ := hLne e
      exact ⟨x, hx, fun m hmN hmu => absurd ⟨m, hmN, hmu⟩ hm⟩
  let req : ∀ D ∈ cs, Fin D.es.length → C := fun D hD i => Classical.choose (hreq_ex D hD i)
  obtain ⟨cF, hcFL, hcFprop, hcFreq⟩ := component_runs_color G F cs hcov hdisj L
    (fun e _ => by rw [hL e]) hLne req
    (fun D hD i => (Classical.choose_spec (hreq_ex D hD i)).1)
    (fun D _ hc => Or.inl (hcycEven D hc))
  -- Verify one-loss at every endpoint of every `m ∈ N`, and finish!
  obtain ⟨c, hc, _⟩ := complete_matching_of_one_loss G L N hN cF hcFL hcFprop
    (fun m _ => by rw [hL m]) (by
      intro m hmN v hvm
      apply one_loss_of_outside_color G F cF v (L m) (hdegF v)
      by_cases hdeg2 : G.degreeIn F v = 2
      · right
        obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by unfold Multigraph.degreeIn at hdeg2; omega : 0 < (G.incEdgesIn F v).card)
        rw [Multigraph.mem_incEdgesIn] at he₀
        obtain ⟨D, hD, he₀D⟩ := hcov e₀ he₀.1
        have hvD : v ∈ D.vs := by
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he₀D
          have hinc := he₀.2
          rw [D.inc_iff_endpoints idx hidx] at hinc
          rcases hinc with rfl | rfl <;> exact List.getElem_mem _
        obtain ⟨i, hveq, hpath_pos⟩ := D.deg_two_at_index v hvD hdeg2
        have hout_req : req D hD i ∉ L m :=
          (Classical.choose_spec (hreq_ex D hD i)).2 m hmN (hveq ▸ hvm)
        have hseen := hcFreq D hD i
        by_cases hcyc : D.isCycle = true
        · have hn : 2 ≤ D.es.length := by have := D.len_spec; simp [hcyc] at this; exact this.2
          rcases hseen.2.2 hcyc hn with hprev | hcur
          · refine ⟨D.es[(cycPrev hn i).1]'(cycPrev hn i).2, D.es_subset _ (List.getElem_mem _), ?_, by rwa [hprev]⟩
            rw [hveq, D.inc_iff_endpoints]
            right
            simp only [hcyc, ↓reduceIte]
            have hnext : ((cycPrev hn i).1 + 1) % D.es.length = i.1 := congrArg Fin.val (cycNext_prev hn i)
            congr 1; exact hnext.symm
          · refine ⟨D.es[i.1]'i.2, D.es_subset _ (List.getElem_mem _), ?_, by rwa [hcur]⟩
            rw [hveq, D.inc_iff_endpoints]; exact Or.inl rfl
        · have hcycf : D.isCycle = false := by cases h : D.isCycle <;> simp_all
          have hpos : 0 < i.1 := hpath_pos hcycf
          rcases hseen.2.1 hcycf hpos with hprev | hcur
          · refine ⟨D.es[i.1 - 1]'(by omega), D.es_subset _ (List.getElem_mem _), ?_, by rwa [hprev]⟩
            rw [hveq, D.inc_iff_endpoints]
            right
            simp only [hcycf, Bool.false_eq_true, ↓reduceIte]
            congr 1; omega
          · refine ⟨D.es[i.1]'i.2, D.es_subset _ (List.getElem_mem _), ?_, by rwa [hcur]⟩
            rw [hveq, D.inc_iff_endpoints]; exact Or.inl rfl
      · left; have := hdegF v; omega)
  exact ⟨c, hc⟩

/-- Theorem 3.3 (`n:union`): General `k`-colour union bound. If `G` admits a proper
`k`-edge colouring (`k ≥ 1`), every list has size ≥ `k`, and at each endpoint of each
edge `e`, every set `J` of `1 ≤ j ≤ k - 2` other incident edges satisfies
`|L(e) ∩ ⋃_{f ∈ J} L(f)| ≤ j + 1`, then the lists suffice. -/
theorem theorem_3_3_union (G : Multigraph V E) (k : ℕ) (hk : 1 ≤ k) (L : E → Finset C)
    (hkcol : G.IsKColorable k)
    (hL : ∀ e, k ≤ (L e).card)
    (hunion : ∀ (v : V) (e : E) (J : Finset E),
      G.Inc v e → (∀ f ∈ J, f ≠ e ∧ G.Inc v f) →
      1 ≤ J.card → J.card ≤ k - 2 →
      (L e ∩ J.biUnion L).card ≤ J.card + 1) :
    G.ListsSuffice L := by
  classical
  by_cases hEempty : IsEmpty E
  · exact ⟨fun e => hEempty.elim e, fun e => hEempty.elim e, fun _ e => hEempty.elim e⟩
  · rw [not_isEmpty_iff] at hEempty
    obtain ⟨e_arb⟩ := hEempty
    have hpos_arb : 0 < (L e_arb).card := by have := hL e_arb; omega
    have hCne : Nonempty C := ⟨Classical.choose (Finset.card_pos.mp hpos_arb)⟩
    -- Strong induction on `k` over edge subsets `S : Finset E`.
    suffices hgen : ∀ (k : ℕ), 1 ≤ k → ∀ (S : Finset E) (L : E → Finset C),
        (∃ col : E → Fin k, G.IsProperColoringOn S col) →
        (∀ e ∈ S, k ≤ (L e).card) →
        (∀ (v : V) (e : E) (J : Finset E),
          e ∈ S → G.Inc v e → (∀ f ∈ J, f ∈ S ∧ f ≠ e ∧ G.Inc v f) →
          1 ≤ J.card → J.card ≤ k - 2 →
          (L e ∩ J.biUnion L).card ≤ J.card + 1) →
        ∃ c : E → C, (∀ e ∈ S, c e ∈ L e) ∧ G.IsProperColoringOn S c by
      obtain ⟨col, hcol⟩ := hkcol
      obtain ⟨c, hcL, hcP⟩ := hgen k hk Finset.univ L
        ⟨col, fun v e₁ e₂ _ _ => hcol v e₁ e₂⟩
        (fun e _ => hL e)
        (fun v e J _ he hJ h1 h2 => hunion v e J he (fun f hf => (hJ f hf).2) h1 h2)
      exact ⟨c, fun e => hcL e (Finset.mem_univ _), fun v e₁ e₂ => hcP v e₁ e₂ (Finset.mem_univ _) (Finset.mem_univ _)⟩
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro hk S L ⟨col, hcol⟩ hLS hunionS
        have hLneS : ∀ e, (if e ∈ S then L e else {Classical.arbitrary C}).Nonempty := by
          intro e; split_ifs with h
          · exact Finset.card_pos.mp (by have := hLS e h; omega)
          · exact Finset.singleton_nonempty _
        by_cases hk1 : k = 1
        · subst hk1
          have hne_of : ∀ e ∈ S, (L e).Nonempty := fun e he =>
            Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hLS e he))
          refine ⟨fun e => if h : e ∈ S then Classical.choose (hne_of e h)
              else Classical.arbitrary C, ?_, ?_⟩
          · intro e he; simp only [dif_pos he]; exact Classical.choose_spec (hne_of e he)
          · intro v e₁ e₂ h₁ h₂ hne_e hi₁ hi₂
            exfalso
            have hc1 : col e₁ = 0 := Fin.ext (by omega)
            have hc2 : col e₂ = 0 := Fin.ext (by omega)
            exact hcol v e₁ e₂ h₁ h₂ hne_e hi₁ hi₂ (hc1.trans hc2.symm)
        · by_cases hk2 : k = 2
          · subst hk2
            -- `S` is a union of two matchings (`col = 0` and `col = 1`), so max degree ≤ 2 and all cycles even!
            have hM0 : G.IsMatching (S.filter (fun e => col e = 0)) := by
              intro v e₁ e₂ h₁ h₂ hi₁ hi₂; by_contra hne
              rw [Finset.mem_filter] at h₁ h₂
              exact hcol v e₁ e₂ h₁.1 h₂.1 hne hi₁ hi₂ (h₁.2.trans h₂.2.symm)
            have hM1 : G.IsMatching (S.filter (fun e => col e = 1)) := by
              intro v e₁ e₂ h₁ h₂ hi₁ hi₂; by_contra hne
              rw [Finset.mem_filter] at h₁ h₂
              exact hcol v e₁ e₂ h₁.1 h₂.1 hne hi₁ hi₂ (h₁.2.trans h₂.2.symm)
            have hSeq : S = S.filter (fun e => col e = 0) ∪ S.filter (fun e => col e = 1) := by
              ext e; simp only [Finset.mem_union, Finset.mem_filter]
              constructor
              · intro he; generalize col e = x; fin_cases x <;> simp [he]
              · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
            have hdegS : ∀ v, G.degreeIn S v ≤ 2 := by
              intro v; rw [hSeq]; exact Multigraph.isMatching_union_deg_le_two hM0 hM1 v
            have hcycEven : ∀ (D : DirectedComponent G S), D.isCycle = true → D.es.length % 2 = 0 :=
              cycle_even_of_two_colors G S col 0 1 hcol (fun e _ => by generalize col e = x; fin_cases x <;> simp)
            obtain ⟨cs, hcov, hdisj⟩ := maxDegTwo_decomp G S hdegS
            let Lpad : E → Finset C := fun e => if e ∈ S then L e else {Classical.arbitrary C}
            have hcomp : ∀ (D : DirectedComponent G S), D ∈ cs →
                ∃ cD : Fin D.es.length → C,
                  (∀ i, cD i ∈ Lpad (D.es[i.1]'i.2)) ∧
                  (D.isCycle = false → ∀ i (hi : i + 1 < D.es.length), cD ⟨i, by omega⟩ ≠ cD ⟨i + 1, hi⟩) ∧
                  (D.isCycle = true → ∀ (hn : 2 ≤ D.es.length) (i : Fin D.es.length), cD i ≠ cD (cycNext hn i)) := by
              intro D _
              by_cases hcyc : D.isCycle = true
              · have hn0 : 2 ≤ D.es.length := by have := D.len_spec; simp [hcyc] at this; exact this.2
                obtain ⟨cD, hcL, hcprop⟩ := even_cycle_two_lists_exists D.es.length hn0 (hcycEven D hcyc)
                  (fun i => L (D.es[i.1]'i.2))
                  (fun i => hLS _ (D.es_subset _ (List.getElem_mem i.2)))
                exact ⟨cD, fun i => by simp only [Lpad, if_pos (D.es_subset _ (List.getElem_mem i.2))]; exact hcL i,
                  fun h => absurd (h.symm.trans hcyc) Bool.false_ne_true, fun _ _ => hcprop⟩
              · have hcycf : D.isCycle = false := by
                  cases h : D.isCycle with
                  | false => rfl
                  | true => exact absurd h hcyc
                have hne_i : ∀ i : Fin D.es.length, (L (D.es[i.1]'i.2)).Nonempty := fun i =>
                  Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hLS _ (D.es_subset _ (List.getElem_mem i.2))))
                let req : Fin D.es.length → C := fun i => Classical.choose (hne_i i)
                obtain ⟨cD, hcL, hcprop, _, _⟩ := path_runs_exists D.es.length
                  (fun i => L (D.es[i.1]'i.2)) req
                  (fun i => hLS _ (D.es_subset _ (List.getElem_mem i.2)))
                  (fun i => Classical.choose_spec (hne_i i))
                exact ⟨cD, fun i => by simp only [Lpad, if_pos (D.es_subset _ (List.getElem_mem i.2))]; exact hcL i,
                  fun _ => hcprop, fun h => absurd (hcycf.symm.trans h) Bool.false_ne_true⟩
            obtain ⟨cS, hcSL, hcSprop, _⟩ := glue_component_colorings G S cs hcov hdisj Lpad hLneS
              (fun D hD => Classical.choose (hcomp D hD))
              (fun D hD => (Classical.choose_spec (hcomp D hD)).1)
              (fun D hD => (Classical.choose_spec (hcomp D hD)).2.1)
              (fun D hD => (Classical.choose_spec (hcomp D hD)).2.2)
            exact ⟨cS, fun e he => by simpa [Lpad, he] using hcSL e he, hcSprop⟩
          · -- `k ≥ 3`: peel off two matching classes (`col = 0` and `col = 1`) as `F`, colour `F`
            -- with `component_runs_color`, delete used colours at each end from `R = S \ F`, and apply IH to `k - 2`!
            have hk3 : 3 ≤ k := by omega
            let c0 : Fin k := ⟨0, by omega⟩
            let c1 : Fin k := ⟨1, by omega⟩
            let F : Finset E := S.filter (fun e => col e = c0 ∨ col e = c1)
            let R : Finset E := S \ F
            have hFsub : F ⊆ S := Finset.filter_subset _ _
            have hRsub : R ⊆ S := Finset.sdiff_subset
            have hM0 : G.IsMatching (S.filter (fun e => col e = c0)) := by
              intro v e₁ e₂ h₁ h₂ hi₁ hi₂; by_contra hne
              rw [Finset.mem_filter] at h₁ h₂
              exact hcol v e₁ e₂ h₁.1 h₂.1 hne hi₁ hi₂ (h₁.2.trans h₂.2.symm)
            have hM1 : G.IsMatching (S.filter (fun e => col e = c1)) := by
              intro v e₁ e₂ h₁ h₂ hi₁ hi₂; by_contra hne
              rw [Finset.mem_filter] at h₁ h₂
              exact hcol v e₁ e₂ h₁.1 h₂.1 hne hi₁ hi₂ (h₁.2.trans h₂.2.symm)
            have hFeq : F = S.filter (fun e => col e = c0) ∪ S.filter (fun e => col e = c1) := by
              ext e; simp [F, Finset.mem_union, Finset.mem_filter, and_or_left]
            have hdegF : ∀ v, G.degreeIn F v ≤ 2 := by
              intro v; rw [hFeq]; exact Multigraph.isMatching_union_deg_le_two hM0 hM1 v
            have hcycEven : ∀ (D : DirectedComponent G F), D.isCycle = true → D.es.length % 2 = 0 :=
              cycle_even_of_two_colors G F col c0 c1
                (fun v e₁ e₂ h₁ h₂ => hcol v e₁ e₂ (hFsub h₁) (hFsub h₂))
                (fun e he => (Finset.mem_filter.mp he).2)
            -- Every vertex `v` has at most `k - 2` incident edges in `R` (since `col` injects `incEdgesIn R v` into `Fin k \ {c0, c1}`).
            have hdegR : ∀ v, (G.incEdgesIn R v).card ≤ k - 2 := by
              intro v
              let img := (G.incEdgesIn R v).image col
              have hinj : Set.InjOn col (G.incEdgesIn R v : Set E) := by
                intro e₁ h₁ e₂ h₂ heq
                by_contra hne
                rw [Finset.mem_coe, Multigraph.mem_incEdgesIn] at h₁ h₂
                exact hcol v e₁ e₂ (hRsub h₁.1) (hRsub h₂.1) hne h₁.2 h₂.2 heq
              have hcard_eq : img.card = (G.incEdgesIn R v).card := Finset.card_image_of_injOn hinj
              have hsub_fin : img ⊆ (Finset.univ.erase c0).erase c1 := by
                intro x hx
                obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
                rw [Multigraph.mem_incEdgesIn, Finset.mem_sdiff] at he
                have hnotF : ¬ (col e = c0 ∨ col e = c1) := fun h =>
                  he.1.2 (Finset.mem_filter.mpr ⟨he.1.1, h⟩)
                push Not at hnotF
                exact Finset.mem_erase.mpr ⟨hnotF.2, Finset.mem_erase.mpr ⟨hnotF.1, Finset.mem_univ _⟩⟩
              have hc01 : c0 ≠ c1 := by intro h; have := congrArg Fin.val h; simp [c0, c1] at this
              have hcard_rhs : ((Finset.univ.erase c0).erase c1).card = k - 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc01.symm, Finset.mem_univ _⟩),
                    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                omega
              rw [← hcard_eq, ← hcard_rhs]
              exact Finset.card_le_card hsub_fin
            obtain ⟨cs, hcov, hdisj⟩ := maxDegTwo_decomp G F hdegF
            let Lpad : E → Finset C := fun e => if e ∈ S then L e else {Classical.arbitrary C}
            -- At each departure `e = D.es[i]` from `u = D.vs[i]`, pick `req ∈ L e \ (incEdgesIn R u).biUnion L`!
            have hreq_ex : ∀ (D : DirectedComponent G F), D ∈ cs → ∀ (i : Fin D.es.length),
                ∃ x ∈ Lpad (D.es[i.1]'i.2),
                  ∀ r ∈ R, G.Inc (D.vs[i.1]'(by cases hc : D.isCycle <;> have := D.len_spec <;> simp [hc] at this ⊢ <;> omega)) r →
                    x ∉ L r := by
              intro D _ i
              let u := D.vs[i.1]'(by cases hc : D.isCycle <;> have := D.len_spec <;> simp [hc] at this ⊢ <;> omega)
              let e := D.es[i.1]'i.2
              have heF : e ∈ F := D.es_subset e (List.getElem_mem i.2)
              have heS : e ∈ S := hFsub heF
              let J := G.incEdgesIn R u
              have hLe_ge : k ≤ (L e).card := hLS e heS
              have hdiff_pos : 0 < (L e \ J.biUnion L).card := by
                by_cases hJ0 : J.card = 0
                · have hJmt : J = ∅ := Finset.card_eq_zero.mp hJ0
                  rw [hJmt, Finset.biUnion_empty, Finset.sdiff_empty]; omega
                · have hJ1 : 1 ≤ J.card := by omega
                  have hJle : J.card ≤ k - 2 := hdegR u
                  have hinc_eu : G.Inc u e := by rw [D.inc_iff_endpoints]; exact Or.inl rfl
                  have hJspec : ∀ f ∈ J, f ∈ S ∧ f ≠ e ∧ G.Inc u f := by
                    intro f hf
                    rw [Multigraph.mem_incEdgesIn] at hf
                    refine ⟨hRsub hf.1, ?_, hf.2⟩
                    intro hfe; subst hfe; exact (Finset.mem_sdiff.mp hf.1).2 heF
                  have hcap := hunionS u e J heS hinc_eu hJspec hJ1 hJle
                  have hsd := Finset.card_sdiff_add_card_inter (L e) (J.biUnion L)
                  omega
              obtain ⟨x, hx⟩ := Finset.card_pos.mp hdiff_pos
              rw [Finset.mem_sdiff] at hx
              refine ⟨x, by change x ∈ if e ∈ S then L e else {Classical.arbitrary C}; rw [if_pos heS]; exact hx.1, fun r hr hru hxr => ?_⟩
              apply hx.2
              exact Finset.mem_biUnion.mpr ⟨r, Multigraph.mem_incEdgesIn.mpr ⟨hr, hru⟩, hxr⟩
            let req : ∀ D ∈ cs, Fin D.es.length → C := fun D hD i => Classical.choose (hreq_ex D hD i)
            obtain ⟨cF, hcFL, hcFprop, hcFreq⟩ := component_runs_color G F cs hcov hdisj Lpad
              (fun e he => by simp only [Lpad, if_pos (hFsub he)]; have := hLS e (hFsub he); omega)
              hLneS req
              (fun D hD i => (Classical.choose_spec (hreq_ex D hD i)).1)
              (fun D _ hc => Or.inl (hcycEven D hc))
            -- One-loss holds at every vertex `v` for every `r ∈ R` incident to `v`!
            have hlossR : ∀ r ∈ R, ∀ v, G.Inc v r → ((G.incEdgesIn F v).image cF ∩ L r).card ≤ 1 := by
              intro r hrR v hvr
              apply one_loss_of_outside_color G F cF v (L r) (hdegF v)
              by_cases hdeg2 : G.degreeIn F v = 2
              · right
                obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by unfold Multigraph.degreeIn at hdeg2; omega : 0 < (G.incEdgesIn F v).card)
                rw [Multigraph.mem_incEdgesIn] at he₀
                obtain ⟨D, hD, he₀D⟩ := hcov e₀ he₀.1
                have hvD : v ∈ D.vs := by
                  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he₀D
                  have hinc := he₀.2; rw [D.inc_iff_endpoints idx hidx] at hinc
                  rcases hinc with rfl | rfl <;> exact List.getElem_mem _
                obtain ⟨i, hveq, hpath_pos⟩ := D.deg_two_at_index v hvD hdeg2
                have hout_req : req D hD i ∉ L r :=
                  (Classical.choose_spec (hreq_ex D hD i)).2 r hrR (hveq ▸ hvr)
                have hseen := hcFreq D hD i
                by_cases hcyc : D.isCycle = true
                · have hn : 2 ≤ D.es.length := by have := D.len_spec; simp [hcyc] at this; exact this.2
                  rcases hseen.2.2 hcyc hn with hprev | hcur
                  · refine ⟨D.es[(cycPrev hn i).1]'(cycPrev hn i).2, D.es_subset _ (List.getElem_mem _), ?_, by rwa [hprev]⟩
                    rw [hveq, D.inc_iff_endpoints]; right; simp only [hcyc, ↓reduceIte]
                    have hnext : ((cycPrev hn i).1 + 1) % D.es.length = i.1 := congrArg Fin.val (cycNext_prev hn i)
                    congr 1; exact hnext.symm
                  · refine ⟨D.es[i.1]'i.2, D.es_subset _ (List.getElem_mem _), ?_, by rwa [hcur]⟩
                    rw [hveq, D.inc_iff_endpoints]; exact Or.inl rfl
                · have hcycf : D.isCycle = false := by cases h : D.isCycle <;> simp_all
                  have hpos : 0 < i.1 := hpath_pos hcycf
                  rcases hseen.2.1 hcycf hpos with hprev | hcur
                  · refine ⟨D.es[i.1 - 1]'(by omega), D.es_subset _ (List.getElem_mem _), ?_, by rwa [hprev]⟩
                    rw [hveq, D.inc_iff_endpoints]; right; simp only [hcycf, Bool.false_eq_true, ↓reduceIte]
                    congr 1; omega
                  · refine ⟨D.es[i.1]'i.2, D.es_subset _ (List.getElem_mem _), ?_, by rwa [hcur]⟩
                    rw [hveq, D.inc_iff_endpoints]; exact Or.inl rfl
              · left; have := hdegF v; omega
            -- Define reduced lists `L'` on `R`: remove colours used on `F` at either endpoint of `r`.
            let L' : E → Finset C := fun r =>
              L r \ (F.filter (fun e => ∃ v, G.Inc v r ∧ G.Inc v e)).image cF
            have hL'sub : ∀ r, L' r ⊆ L r := fun r => Finset.sdiff_subset
            have hL'card : ∀ r ∈ R, k - 2 ≤ (L' r).card := by
              intro r hr
              obtain ⟨u, w, hend⟩ := G.exists_ends r
              have hu : G.Inc u r := by change u ∈ G.ends r; rw [hend]; simp
              have hw : G.Inc w r := by change w ∈ G.ends r; rw [hend]; simp
              have hbad_sub : L r ∩ (F.filter (fun e => ∃ v, G.Inc v r ∧ G.Inc v e)).image cF ⊆
                  ((G.incEdgesIn F u).image cF ∩ L r) ∪ ((G.incEdgesIn F w).image cF ∩ L r) := by
                intro x hx
                rw [Finset.mem_inter, Finset.mem_image] at hx
                obtain ⟨hxL, e, he, rfl⟩ := hx
                rw [Finset.mem_filter] at he
                obtain ⟨heF, v, hvr, hve⟩ := he
                have hvw : v = u ∨ v = w := by
                  have : v ∈ s(u, w) := by rw [← hend]; exact hvr
                  exact Sym2.mem_iff.mp this
                rw [Finset.mem_union]
                rcases hvw with rfl | rfl
                · left; exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨e, Multigraph.mem_incEdgesIn.mpr ⟨heF, hve⟩, rfl⟩, hxL⟩
                · right; exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨e, Multigraph.mem_incEdgesIn.mpr ⟨heF, hve⟩, rfl⟩, hxL⟩
              have hcap_le : (L r ∩ (F.filter (fun e => ∃ v, G.Inc v r ∧ G.Inc v e)).image cF).card ≤ 2 :=
                calc _ ≤ (((G.incEdgesIn F u).image cF ∩ L r) ∪ ((G.incEdgesIn F w).image cF ∩ L r)).card :=
                      Finset.card_le_card hbad_sub
                  _ ≤ ((G.incEdgesIn F u).image cF ∩ L r).card + ((G.incEdgesIn F w).image cF ∩ L r).card :=
                      Finset.card_union_le _ _
                  _ ≤ 1 + 1 := Nat.add_le_add (hlossR r hr u hu) (hlossR r hr w hw)
              have hsd : (L' r).card + (L r ∩ (F.filter (fun e => ∃ v, G.Inc v r ∧ G.Inc v e)).image cF).card = (L r).card :=
                Finset.card_sdiff_add_card_inter (L r) ((F.filter (fun e => ∃ v, G.Inc v r ∧ G.Inc v e)).image cF)
              have hLr := hLS r (hRsub hr)
              omega
            -- Reindex `col` on `R` into `Fin (k - 2)`!
            let colR : E → Fin (k - 2) := fun e =>
              if h : 2 ≤ (col e).1 then ⟨(col e).1 - 2, by omega⟩ else ⟨0, by omega⟩
            have hcolR_prop : G.IsProperColoringOn R colR := by
              intro v e₁ e₂ h₁ h₂ hne hi₁ hi₂ heq
              have hge1 : 2 ≤ (col e₁).1 := by
                have hnot := (Finset.mem_sdiff.mp h₁).2
                have hc : col e₁ ≠ c0 ∧ col e₁ ≠ c1 := by
                  constructor <;> intro hc <;> apply hnot <;> exact Finset.mem_filter.mpr ⟨hRsub h₁, by simp [hc]⟩
                have hv0 : (col e₁).1 ≠ 0 := fun h => hc.1 (Fin.ext h)
                have hv1 : (col e₁).1 ≠ 1 := fun h => hc.2 (Fin.ext h)
                omega
              have hge2 : 2 ≤ (col e₂).1 := by
                have hnot := (Finset.mem_sdiff.mp h₂).2
                have hc : col e₂ ≠ c0 ∧ col e₂ ≠ c1 := by
                  constructor <;> intro hc <;> apply hnot <;> exact Finset.mem_filter.mpr ⟨hRsub h₂, by simp [hc]⟩
                have hv0 : (col e₂).1 ≠ 0 := fun h => hc.1 (Fin.ext h)
                have hv1 : (col e₂).1 ≠ 1 := fun h => hc.2 (Fin.ext h)
                omega
              simp only [colR, dif_pos hge1, dif_pos hge2, Fin.mk.injEq] at heq
              exact hcol v e₁ e₂ (hRsub h₁) (hRsub h₂) hne hi₁ hi₂ (Fin.ext (by omega))
            -- Apply IH to `k - 2` on `R` with `L'`!
            obtain ⟨cR, hcRL, hcRprop⟩ := ih (k - 2) (by omega) (by omega) R L'
              ⟨colR, hcolR_prop⟩ hL'card (by
                intro v e J heR hev hJ hJ1 hJle
                have hsub : L' e ∩ J.biUnion L' ⊆ L e ∩ J.biUnion L := by
                  intro x hx
                  rw [Finset.mem_inter, Finset.mem_biUnion] at hx ⊢
                  obtain ⟨hx1, f, hf, hxf⟩ := hx
                  exact ⟨hL'sub e hx1, f, hf, hL'sub f hxf⟩
                calc (L' e ∩ J.biUnion L').card
                    ≤ (L e ∩ J.biUnion L).card := Finset.card_le_card hsub
                  _ ≤ J.card + 1 := hunionS v e J (hRsub heR) hev
                        (fun f hf => ⟨hRsub (hJ f hf).1, (hJ f hf).2⟩) hJ1 (by omega))
            -- Combine `cF` on `F` and `cR` on `R`!
            refine ⟨fun e => if e ∈ F then cF e else cR e, ?_, ?_⟩
            · intro e heS
              by_cases heF : e ∈ F
              · simp only [if_pos heF]; simpa [Lpad, heS] using hcFL e heF
              · simp only [if_neg heF]
                exact hL'sub e (hcRL e (Finset.mem_sdiff.mpr ⟨heS, heF⟩))
            · intro v e₁ e₂ h₁ h₂ hne hi₁ hi₂
              by_cases hf₁ : e₁ ∈ F <;> by_cases hf₂ : e₂ ∈ F
              · simp only [if_pos hf₁, if_pos hf₂]; exact hcFprop v e₁ e₂ hf₁ hf₂ hne hi₁ hi₂
              · simp only [if_pos hf₁, if_neg hf₂]
                have hr₂ : e₂ ∈ R := Finset.mem_sdiff.mpr ⟨h₂, hf₂⟩
                have hmem := Finset.mem_sdiff.mp (hcRL e₂ hr₂)
                intro heq
                apply hmem.2
                exact Finset.mem_image.mpr ⟨e₁, Finset.mem_filter.mpr ⟨hf₁, v, hi₂, hi₁⟩, heq⟩
              · simp only [if_neg hf₁, if_pos hf₂]
                have hr₁ : e₁ ∈ R := Finset.mem_sdiff.mpr ⟨h₁, hf₁⟩
                have hmem := Finset.mem_sdiff.mp (hcRL e₁ hr₁)
                intro heq
                apply hmem.2
                exact Finset.mem_image.mpr ⟨e₂, Finset.mem_filter.mpr ⟨hf₂, v, hi₁, hi₂⟩, heq.symm⟩
              · simp only [if_neg hf₁, if_neg hf₂]
                exact hcRprop v e₁ e₂ (Finset.mem_sdiff.mpr ⟨h₁, hf₁⟩) (Finset.mem_sdiff.mpr ⟨h₂, hf₂⟩) hne hi₁ hi₂

end DistinctAndUnion

end LocalListEdgeColouring
