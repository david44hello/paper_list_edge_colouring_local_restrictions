-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalListEdgeColouring.PartVIII_Main

import Mathlib.Tactic

@[expose] public section

namespace LocalListEdgeColouring

/-!
# Part VIII (Sections 47 & 49): Main Theorems (`z:prop:requests`, `z:cor:slots`, `z:thm:third`, `z:cor:smaller`)
-/

section RequestsMain

variable {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]

-- `CyclePassesParityTest` is defined in `LocalListEdgeColouring.PaperDefs`.

/-- Proposition 47.1 (`z:prop:requests`): Given a subgraph `F` oriented by `O` whose components
are paths and even cycles, reduced lists `L'` of size ≥ 2 on `F`, and requests `req` at a set
`R` of degree-2 vertices of `F` (each requested colour belonging to the reduced list of the
departing edge), there exists a proper colouring of `F` from `L'` satisfying all requests if
and only if every cycle of `F` with requests and all gaps rigid has an even number of changes
in its cyclic sequence of request colours. -/
theorem proposition_65_1_requests [Nonempty C] (G : Multigraph V E) (F : Finset E)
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
  classical
  constructor
  · -- `(→)`: restrict any global colouring `cF` to a cycle `D` respecting `O` and apply `cycle_requests_iff`!
    rintro ⟨cF, hcFL, hcFP, hcFreq⟩ D hDO hc
    unfold CyclePassesParityTest; dsimp only
    have hlen : D.vs.length = D.es.length ∧ 2 ≤ D.es.length := by
      have := D.len_spec; simp [hc] at this; exact this
    intro hRD
    let m := D.es.length
    let RD : Finset (Fin m) := Finset.univ.filter (fun i => D.vs[i.1]'(by omega) ∈ R)
    have hreqD : ∀ i ∈ RD, req (D.vs[i.1]'(by omega)) ∈ L' (D.es[i.1]'i.2) := by
      intro i hi
      have hvR : D.vs[i.1]'(by omega) ∈ R := (Finset.mem_filter.mp hi).2
      have hdir := hDO i.1 i.2
      exact hreq _ hvR _ (D.es_subset _ (List.getElem_mem i.2)) (congrArg Prod.fst hdir)
    have hiff := cycle_requests_iff hlen.2 (heven D hc) (fun i => L' (D.es[i.1]'i.2))
      (fun i => hL' _ (D.es_subset _ (List.getElem_mem i.2))) RD hRD
      (fun i => req (D.vs[i.1]'(by omega))) hreqD
    apply hiff.mp
    refine ⟨fun i => cF (D.es[i.1]'i.2),
      fun i => hcFL _ (D.es_subset _ (List.getElem_mem i.2)), ?_, ?_⟩
    · intro i
      have hne_i : i.1 ≠ (cycNext hlen.2 i).1 := by
        simp only [cycNext]
        by_cases hlast : i.1 + 1 = m
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m)]; omega
      have hne_e : D.es[i.1]'i.2 ≠ D.es[(cycNext hlen.2 i).1]'(cycNext hlen.2 i).2 := by
        intro heq
        have := (List.nodup_iff_injective_getElem.mp D.es_nodup) (a₁ := i) (a₂ := cycNext hlen.2 i) heq
        exact hne_i (congrArg Fin.val this)
      let w := D.vs[(i.1 + 1) % m]'(by rw [hlen.1]; exact Nat.mod_lt _ (by omega))
      have hinc1 : G.Inc w (D.es[i.1]'i.2) := by rw [D.inc_iff_endpoints]; simp [hc, w, m]
      have hinc2 : G.Inc w (D.es[(cycNext hlen.2 i).1]'(cycNext hlen.2 i).2) := by
        rw [D.inc_iff_endpoints]; left; rfl
      exact hcFP w _ _ (D.es_subset _ (List.getElem_mem _)) (D.es_subset _ (List.getElem_mem _)) hne_e hinc1 hinc2
    · intro i hi
      have hvR : D.vs[i.1]'(by omega) ∈ R := (Finset.mem_filter.mp hi).2
      obtain ⟨e, heF, heInc, heCol⟩ := hcFreq _ hvR
      have heD : e ∈ D.es := D.closed_in_F _ (List.getElem_mem _) e heF heInc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem heD
      rw [D.inc_iff_endpoints j hj] at heInc
      simp only [hc, ↓reduceIte] at heInc
      have hinj := List.nodup_iff_injective_getElem.mp D.vs_nodup
      rcases heInc with h | h
      · have hji : j = i.1 := by
          have := hinj (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j, by omega⟩) h
          simp at this; exact this.symm
        right; subst hji; exact heCol
      · have hji : (j + 1) % m = i.1 := by
          have := hinj (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨(j + 1) % m, by rw [hlen.1]; exact Nat.mod_lt _ (by omega)⟩) h
          simp at this; exact this.symm
        have hjprev : j = (cycPrev hlen.2 i).1 := by
          have : cycNext hlen.2 ⟨j, hj⟩ = i := Fin.ext hji
          have := congrArg (cycPrev hlen.2) this
          rw [cycPrev_next] at this
          exact congrArg Fin.val this
        left; subst hjprev; exact heCol
  · -- `(←)`: decompose `F` along `O` via `oriented_decomp`, solve each component, and glue!
    intro hpar
    by_cases hFmt : F = ∅
    · subst hFmt
      have hRmt : R = ∅ := by
        ext v; simp only [Finset.notMem_empty, iff_false]
        intro hvR; have h2 := hRdeg v hvR
        simp [Multigraph.degreeIn, Multigraph.incEdgesIn] at h2
      subst hRmt
      exact ⟨fun _ => Classical.arbitrary C, fun _ h => by simp at h, fun _ _ _ h => by simp at h, fun _ h => by simp at h⟩
    · let Lpad : E → Finset C := fun e => if e ∈ F then L' e else {Classical.arbitrary C}
      have hLpad_ne : ∀ e, (Lpad e).Nonempty := by
        intro e; simp only [Lpad]; split_ifs with h
        · exact Finset.card_pos.mp (by have := hL' e h; omega)
        · exact Finset.singleton_nonempty _
      obtain ⟨cs, hcsO, hcov, hdisj⟩ := oriented_decomp G F O
      have hcomp : ∀ (D : DirectedComponent G F) (hD : D ∈ cs),
          ∃ cD : Fin D.es.length → C,
            (∀ i, cD i ∈ Lpad (D.es[i.1]'i.2)) ∧
            (D.isCycle = false → ∀ i (hi : i + 1 < D.es.length), cD ⟨i, by omega⟩ ≠ cD ⟨i + 1, hi⟩) ∧
            (D.isCycle = true → ∀ (hn : 2 ≤ D.es.length) (i : Fin D.es.length), cD i ≠ cD (cycNext hn i)) ∧
            (∀ i : Fin D.es.length,
              let v := D.vs[i.1]'(by cases hc : D.isCycle <;> have := D.len_spec <;> simp [hc] at this ⊢ <;> omega)
              v ∈ R →
                (D.isCycle = false → ∀ (hpos : 0 < i.1), cD ⟨i.1 - 1, by omega⟩ = req v ∨ cD i = req v) ∧
                (D.isCycle = true → ∀ (hn : 2 ≤ D.es.length), cD (cycPrev hn i) = req v ∨ cD i = req v)) := by
        intro D hD
        have hDO := hcsO D hD
        by_cases hcyc : D.isCycle = true
        · have hlen : D.vs.length = D.es.length ∧ 2 ≤ D.es.length := by
            have := D.len_spec; simp [hcyc] at this; exact this
          let RD : Finset (Fin D.es.length) := Finset.univ.filter (fun i => D.vs[i.1]'(by omega) ∈ R)
          by_cases hRD : RD.Nonempty
          · have hreqD : ∀ i ∈ RD, req (D.vs[i.1]'(by omega)) ∈ L' (D.es[i.1]'i.2) := by
              intro i hi
              have hvR : D.vs[i.1]'(by omega) ∈ R := (Finset.mem_filter.mp hi).2
              exact hreq _ hvR _ (D.es_subset _ (List.getElem_mem i.2)) (congrArg Prod.fst (hDO i.1 i.2))
            have hpass := hpar D hDO hcyc hRD
            obtain ⟨cD, hcL, hcP, hcReq⟩ := (cycle_requests_iff hlen.2 (heven D hcyc)
              (fun i => L' (D.es[i.1]'i.2)) (fun i => hL' _ (D.es_subset _ (List.getElem_mem i.2)))
              RD hRD (fun i => req (D.vs[i.1]'(by omega))) hreqD).mpr hpass
            refine ⟨cD, fun i => by simp [Lpad, D.es_subset _ (List.getElem_mem i.2), hcL i],
              fun h => by simp [hcyc] at h, fun _ _ => hcP, ?_⟩
            intro i; dsimp only; intro hvR
            refine ⟨fun h => by simp [hcyc] at h, fun _ _ => ?_⟩
            exact hcReq i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR⟩)
          · obtain ⟨cD, hcL, hcP⟩ := even_cycle_two_lists_exists D.es.length hlen.2 (heven D hcyc)
              (fun i => L' (D.es[i.1]'i.2)) (fun i => hL' _ (D.es_subset _ (List.getElem_mem i.2)))
            refine ⟨cD, fun i => by simp [Lpad, D.es_subset _ (List.getElem_mem i.2), hcL i],
              fun h => by simp [hcyc] at h, fun _ _ => hcP, ?_⟩
            intro i; dsimp only; intro hvR
            exfalso; exact hRD ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR⟩⟩
        · have hcycf : D.isCycle = false := by cases h : D.isCycle <;> simp_all
          have hlen : D.vs.length = D.es.length + 1 := by
            have := D.len_spec; simp [hcycf] at this; exact this
          have hne_i : ∀ i : Fin D.es.length, (L' (D.es[i.1]'i.2)).Nonempty := fun i =>
            Finset.card_pos.mp (by have := hL' _ (D.es_subset _ (List.getElem_mem i.2)); omega)
          let reqD : Fin D.es.length → C := fun i =>
            if D.vs[i.1]'(by omega) ∈ R then req (D.vs[i.1]'(by omega)) else Classical.choose (hne_i i)
          have hreqD : ∀ i, reqD i ∈ L' (D.es[i.1]'i.2) := by
            intro i; simp only [reqD]; split_ifs with hvR
            · exact hreq _ hvR _ (D.es_subset _ (List.getElem_mem i.2)) (congrArg Prod.fst (hDO i.1 i.2))
            · exact Classical.choose_spec (hne_i i)
          obtain ⟨cD, hcL, hcP, _, hcReq⟩ := path_runs_exists D.es.length
            (fun i => L' (D.es[i.1]'i.2)) reqD
            (fun i => hL' _ (D.es_subset _ (List.getElem_mem i.2))) hreqD
          refine ⟨cD, fun i => by simp [Lpad, D.es_subset _ (List.getElem_mem i.2), hcL i],
            fun _ => hcP, fun h => by simp [hcycf] at h, ?_⟩
          intro i; dsimp only; intro hvR
          refine ⟨fun _ hpos => ?_, fun h => by simp [hcycf] at h⟩
          have h1 := hcReq (i.1 - 1) (by omega)
          have hfin : (⟨i.1 - 1 + 1, by omega⟩ : Fin D.es.length) = i := Fin.ext (by dsimp; omega)
          rw [hfin] at h1
          simpa [reqD, hvR] using h1
      obtain ⟨cF, hcFL, hcFP, hcF_at⟩ := glue_component_colorings G F cs hcov hdisj Lpad hLpad_ne
        (fun D hD => Classical.choose (hcomp D hD))
        (fun D hD => (Classical.choose_spec (hcomp D hD)).1)
        (fun D hD => (Classical.choose_spec (hcomp D hD)).2.1)
        (fun D hD => (Classical.choose_spec (hcomp D hD)).2.2.1)
      refine ⟨cF, fun e he => by simpa [Lpad, he] using hcFL e he, hcFP, ?_⟩
      intro v hvR
      have hdeg2 := hRdeg v hvR
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by unfold Multigraph.degreeIn at hdeg2; omega : 0 < (G.incEdgesIn F v).card)
      rw [Multigraph.mem_incEdgesIn] at he₀
      obtain ⟨D, hD, he₀D⟩ := hcov e₀ he₀.1
      have hvD : v ∈ D.vs := by
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he₀D
        have hinc := he₀.2; rw [D.inc_iff_endpoints idx hidx] at hinc
        rcases hinc with rfl | rfl <;> exact List.getElem_mem _
      obtain ⟨i, hveq, hpath_pos⟩ := D.deg_two_at_index v hvD hdeg2
      have hsat := (Classical.choose_spec (hcomp D hD)).2.2.2 i (hveq ▸ hvR)
      by_cases hcyc : D.isCycle = true
      · have hn : 2 ≤ D.es.length := by have := D.len_spec; simp [hcyc] at this; exact this.2
        rcases hsat.2 hcyc hn with hprev | hcur
        · refine ⟨D.es[(cycPrev hn i).1]'(cycPrev hn i).2, D.es_subset _ (List.getElem_mem _), ?_, ?_⟩
          · rw [hveq, D.inc_iff_endpoints]; right; simp only [hcyc, ↓reduceIte]
            have hnext : ((cycPrev hn i).1 + 1) % D.es.length = i.1 := congrArg Fin.val (cycNext_prev hn i)
            simp only [hnext]
          · rw [hcF_at D hD, hprev, ← hveq]
        · refine ⟨D.es[i.1]'i.2, D.es_subset _ (List.getElem_mem _), ?_, ?_⟩
          · rw [hveq, D.inc_iff_endpoints]; exact Or.inl rfl
          · rw [hcF_at D hD, hcur, ← hveq]
      · have hcycf : D.isCycle = false := by cases h : D.isCycle <;> simp_all
        have hpos : 0 < i.1 := hpath_pos hcycf
        rcases hsat.1 hcycf hpos with hprev | hcur
        · refine ⟨D.es[i.1 - 1]'(by omega), D.es_subset _ (List.getElem_mem _), ?_, ?_⟩
          · rw [hveq, D.inc_iff_endpoints]; right; simp only [hcycf, Bool.false_eq_true, ↓reduceIte]
            congr 1; omega
          · rw [hcF_at D hD, hprev, ← hveq]
        · refine ⟨D.es[i.1]'i.2, D.es_subset _ (List.getElem_mem _), ?_, ?_⟩
          · rw [hveq, D.inc_iff_endpoints]; exact Or.inl rfl
          · rw [hcF_at D hD, hcur, ← hveq]

/-- Helper: completing a partial precolouring on a subset `M ⊆ N` of a matching `N` with
reduced lists on `F = univ \ N` and requests at all deg-2 `F`-endpoints of `N \ M`. -/
lemma extend_precolored_matching [Nonempty C] (G : Multigraph V E) (L : E → Finset C)
    (hL : ∀ e, (L e).card = 3)
    (N M : Finset E) (hN : G.IsMatching N) (hMsub : M ⊆ N)
    (O : OrientedSubgraph G (Finset.univ \ N))
    (heven : ∀ D : DirectedComponent G (Finset.univ \ N), D.isCycle = true → D.es.length % 2 = 0)
    (pre : E → C) (hpreL : ∀ m ∈ M, pre m ∈ L m)
    (hred2 : ∀ e ∈ Finset.univ \ N,
      2 ≤ (L e \ (M.filter (fun m => ∃ v, G.Inc v m ∧ G.Inc v e)).image pre).card)
    (req : V → C)
    (hreq_out : ∀ m ∈ N \ M, ∀ v, G.Inc v m → G.degreeIn (Finset.univ \ N) v = 2 → req v ∉ L m)
    (hreq_mem : ∀ m ∈ N \ M, ∀ v, G.Inc v m → G.degreeIn (Finset.univ \ N) v = 2 →
      ∀ e ∈ Finset.univ \ N, (O.dir e).1 = v →
        req v ∈ L e \ (M.filter (fun m' => ∃ w, G.Inc w m' ∧ G.Inc w e)).image pre)
    (hpar : ∀ D : DirectedComponent G (Finset.univ \ N), D.RespectsOrientation O →
      ∀ (hc : D.isCycle = true),
        CyclePassesParityTest G (Finset.univ \ N)
          (fun e => L e \ (M.filter (fun m => ∃ v, G.Inc v m ∧ G.Inc v e)).image pre)
          (Finset.univ.filter (fun v => G.degreeIn (Finset.univ \ N) v = 2 ∧ ∃ m ∈ N \ M, G.Inc v m))
          req D hc) :
    ∃ c : E → C,
      G.IsProperListColoring L c ∧
      (∀ m ∈ M, c m = pre m) ∧
      (∀ m ∈ N \ M, ∀ v, G.Inc v m → ((G.incEdgesIn (Finset.univ \ N) v).image c ∩ L m).card ≤ 1) := by
  classical
  let F := Finset.univ \ N
  let L' : E → Finset C := fun e => L e \ (M.filter (fun m => ∃ v, G.Inc v m ∧ G.Inc v e)).image pre
  let R : Finset V := Finset.univ.filter (fun v => G.degreeIn F v = 2 ∧ ∃ m ∈ N \ M, G.Inc v m)
  obtain ⟨cF, hcFL, hcFP, hcFreq⟩ := (proposition_65_1_requests G F O heven L' hred2 R
    (fun v hv => (Finset.mem_filter.mp hv).2.1) req
    (fun v hv e he hdir => by
      obtain ⟨hdeg2, m, hm, hvm⟩ := (Finset.mem_filter.mp hv).2
      exact hreq_mem m hm v hvm hdeg2 e he hdir)).mpr hpar
  -- Complete every uncoloured matching edge `m ∈ N \ M` independently (each loses ≤ 1 colour per end)!
  have hloss_un : ∀ m ∈ N \ M, ∀ v, G.Inc v m → ((G.incEdgesIn F v).image cF ∩ L m).card ≤ 1 := by
    intro m hm v hvm
    apply one_loss_of_outside_color G F cF v (L m) (O.deg_le_two v)
    by_cases hdeg2 : G.degreeIn F v = 2
    · right
      have hvR : v ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg2, m, hm, hvm⟩
      obtain ⟨e, heF, hve, hcol⟩ := hcFreq v hvR
      exact ⟨e, heF, hve, by rw [hcol]; exact hreq_out m hm v hvm hdeg2⟩
    · left; have hle : G.degreeIn F v ≤ 2 := O.deg_le_two v; omega
  have hpick_un : ∀ m ∈ N \ M, ∃ x ∈ L m, ∀ v, G.Inc v m → ∀ e ∈ F, G.Inc v e → cF e ≠ x := by
    intro m hm
    obtain ⟨u, w, hend⟩ := G.exists_ends m
    have hu : G.Inc u m := by change u ∈ G.ends m; rw [hend]; simp
    have hw : G.Inc w m := by change w ∈ G.ends m; rw [hend]; simp
    let badU := (G.incEdgesIn F u).image cF ∩ L m
    let badW := (G.incEdgesIn F w).image cF ∩ L m
    have hbad_le : (badU ∪ badW).card ≤ 2 :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add (hloss_un m hm u hu) (hloss_un m hm w hw))
    have hpos : 0 < (L m \ (badU ∪ badW)).card := by
      have h1 := Finset.card_sdiff_add_card_inter (L m) (badU ∪ badW)
      have h2 : (L m ∩ (badU ∪ badW)).card ≤ (badU ∪ badW).card := Finset.card_le_card Finset.inter_subset_right
      have h3 := hL m; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_sdiff, Finset.mem_union] at hx
    refine ⟨x, hx.1, ?_⟩
    intro v hv e he hve heq
    have hvw : v = u ∨ v = w := Sym2.mem_iff.mp (hend ▸ hv)
    rcases hvw with rfl | rfl
    · exact hx.2 (Or.inl (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨e, Multigraph.mem_incEdgesIn.mpr ⟨he, hve⟩, heq⟩, hx.1⟩))
    · exact hx.2 (Or.inr (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨e, Multigraph.mem_incEdgesIn.mpr ⟨he, hve⟩, heq⟩, hx.1⟩))
  let c : E → C := fun e =>
    if hm : e ∈ M then pre e
    else if hu : e ∈ N \ M then Classical.choose (hpick_un e hu)
    else cF e
  have hc_on_F : ∀ e ∈ F, c e = cF e := by
    intro e he
    have hnN : e ∉ N := (Finset.mem_sdiff.mp he).2
    have hnM : e ∉ M := fun h => hnN (hMsub h)
    have hnU : e ∉ N \ M := fun h => hnN (Finset.mem_sdiff.mp h).1
    simp [c, hnM, hnN]
  refine ⟨c, ⟨?_, ?_⟩, fun m hm => by simp [c, hm], ?_⟩
  · intro e
    by_cases hm : e ∈ M
    · simp only [c, dif_pos hm]; exact hpreL e hm
    · by_cases hu : e ∈ N \ M
      · simp only [c, dif_neg hm, dif_pos hu]; exact (Classical.choose_spec (hpick_un e hu)).1
      · simp only [c, dif_neg hm, dif_neg hu]
        have heF : e ∈ F := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun heN => hu (Finset.mem_sdiff.mpr ⟨heN, hm⟩)⟩
        exact Finset.sdiff_subset (hcFL e heF)
  · intro v e₁ e₂ hne h₁ h₂
    by_cases he1N : e₁ ∈ N <;> by_cases he2N : e₂ ∈ N
    · exact absurd (hN v e₁ e₂ he1N he2N h₁ h₂) hne
    · have he2F : e₂ ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he2N⟩
      rw [hc_on_F e₂ he2F]
      by_cases hm1 : e₁ ∈ M
      · simp only [c, dif_pos hm1]
        have hmem := Finset.mem_sdiff.mp (hcFL e₂ he2F)
        intro heq; apply hmem.2
        exact Finset.mem_image.mpr ⟨e₁, Finset.mem_filter.mpr ⟨hm1, v, h₁, h₂⟩, heq⟩
      · have hu1 : e₁ ∈ N \ M := Finset.mem_sdiff.mpr ⟨he1N, hm1⟩
        simp only [c, dif_neg hm1, dif_pos hu1]
        exact ((Classical.choose_spec (hpick_un e₁ hu1)).2 v h₁ e₂ he2F h₂).symm
    · have he1F : e₁ ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he1N⟩
      rw [hc_on_F e₁ he1F]
      by_cases hm2 : e₂ ∈ M
      · simp only [c, dif_pos hm2]
        have hmem := Finset.mem_sdiff.mp (hcFL e₁ he1F)
        intro heq; apply hmem.2
        exact Finset.mem_image.mpr ⟨e₂, Finset.mem_filter.mpr ⟨hm2, v, h₂, h₁⟩, heq.symm⟩
      · have hu2 : e₂ ∈ N \ M := Finset.mem_sdiff.mpr ⟨he2N, hm2⟩
        simp only [c, dif_neg hm2, dif_pos hu2]
        exact (Classical.choose_spec (hpick_un e₂ hu2)).2 v h₂ e₁ he1F h₁
    · have he1F : e₁ ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he1N⟩
      have he2F : e₂ ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he2N⟩
      rw [hc_on_F e₁ he1F, hc_on_F e₂ he2F]
      exact hcFP v e₁ e₂ he1F he2F hne h₁ h₂
  · intro m hm v hvm
    have himg : (G.incEdgesIn F v).image c = (G.incEdgesIn F v).image cF := by
      apply Finset.image_congr; intro e he
      exact hc_on_F e (Multigraph.mem_incEdgesIn.mp he).1
    rw [himg]; exact hloss_un m hm v hvm

-- `ContactAdj` is defined in `LocalListEdgeColouring.PaperDefs`.

/-- Corollary 47.2 (`z:cor:slots`): On a 4-colour palette, if each connected component of the
contact graph has a colour common to all its marks' lists avoiding the missing colour of every
unmarked edge whose degree-3 departure enters a port of that component, and each cycle of `F`
meets at most two distinct lists of unmarked matching edges, then there is a proper list
colouring with no bad ends. -/
theorem corollary_65_2_slots [Fintype C] (hC4 : Fintype.card C = 4)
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
  classical
  have hCne : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  let F := Finset.univ \ N
  let M : Finset E := N.filter (fun m => IsMarkedEdge G L N O m)
  -- For any 3-element list `S : Finset C` in a 4-element palette `C`, there is a unique missing colour!
  have hmiss_ex : ∀ S : Finset C, S.card = 3 → ∃ a : C, a ∉ S ∧ Finset.univ \ S = {a} := by
    intro S hS
    have hcard : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hC4, hS]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have hamem : a ∈ Finset.univ \ S := by rw [ha]; simp
    exact ⟨a, (Finset.mem_sdiff.mp hamem).2, ha⟩
  let miss : Finset C → C := fun S =>
    if h : S.card = 3 then Classical.choose (hmiss_ex S h) else Classical.arbitrary C
  have hmiss_not : ∀ S : Finset C, S.card = 3 → miss S ∉ S := fun S hS => by
    simp only [miss, dif_pos hS]; exact (Classical.choose_spec (hmiss_ex S hS)).1
  have hmiss_in_other : ∀ S₁ S₂ : Finset C, S₁.card = 3 → S₂.card = 3 → S₁ ≠ S₂ → miss S₁ ∈ S₂ := by
    intro S₁ S₂ h1 h2 hne
    by_contra hnot
    have hsub : S₂ ⊆ S₁ := by
      intro x hx
      by_contra hx1
      have hxm : x ∈ Finset.univ \ S₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx1⟩
      have hspec : Finset.univ \ S₁ = {miss S₁} := by
        simp only [miss, dif_pos h1]; exact (Classical.choose_spec (hmiss_ex S₁ h1)).2
      rw [hspec, Finset.mem_singleton] at hxm
      exact hnot (hxm ▸ hx)
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  let req : V → C := fun v =>
    if h : ∃ u ∈ N \ M, G.Inc v u then miss (L (Classical.choose h)) else Classical.arbitrary C
  have hreq_eq : ∀ u ∈ N \ M, ∀ v, G.Inc v u → req v = miss (L u) := by
    intro u hu v hvu
    have hex : ∃ u' ∈ N \ M, G.Inc v u' := ⟨u, hu, hvu⟩
    simp only [req, dif_pos hex]
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = u :=
      hN v _ _ (Finset.mem_sdiff.mp hspec.1).1 (Finset.mem_sdiff.mp hu).1 hspec.2 hvu
    rw [heq]
  -- Every `e ∈ F` loses at most 1 colour from `M` (two incident marks are contact-adjacent hence share `assign`)!
  have hred2 : ∀ e ∈ F, 2 ≤ (L e \ (M.filter (fun m => ∃ v, G.Inc v m ∧ G.Inc v e)).image assign).card := by
    intro e he
    have himg_le1 : ((M.filter (fun m => ∃ v, G.Inc v m ∧ G.Inc v e)).image assign).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro c₁ hc₁ c₂ hc₂
      obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hc₂
      rw [Finset.mem_filter] at hm₁ hm₂
      obtain ⟨v₁, hv1m, hv1e⟩ := hm₁.2
      obtain ⟨v₂, hv2m, hv2e⟩ := hm₂.2
      by_cases hv12 : v₁ = v₂
      · subst hv12
        have := hN v₁ m₁ m₂ (Finset.mem_filter.mp hm₁.1).1 (Finset.mem_filter.mp hm₂.1).1 hv1m hv2m
        rw [this]
      · have hend : G.ends e = s(v₁, v₂) := by
          obtain ⟨a, b, hab⟩ := G.exists_ends e
          change v₁ ∈ G.ends e at hv1e
          change v₂ ∈ G.ends e at hv2e
          have h1 := Sym2.mem_iff.mp (hab ▸ hv1e)
          have h2 := Sym2.mem_iff.mp (hab ▸ hv2e)
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact absurd rfl hv12
          · exact hab
          · rw [hab, Sym2.eq_swap]
          · exact absurd rfl hv12
        exact hassignComp m₁ m₂ ⟨(Finset.mem_filter.mp hm₁.1).2, (Finset.mem_filter.mp hm₂.1).2,
          e, he, v₁, v₂, hend, hv1m, hv2m⟩
    have hsd := Finset.card_sdiff_add_card_inter (L e) ((M.filter (fun m => ∃ v, G.Inc v m ∧ G.Inc v e)).image assign)
    have hcap : (L e ∩ (M.filter (fun m => ∃ v, G.Inc v m ∧ G.Inc v e)).image assign).card ≤ 1 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) himg_le1
    have hLe := hL e; omega
  obtain ⟨c, hcP, _, hloss⟩ := extend_precolored_matching G L hL N M hN (Finset.filter_subset _ _) O heven assign
    (fun m hm => hassignL m (Finset.mem_filter.mp hm).2)
    hred2 req
    (fun u hu v hvu _ => by rw [hreq_eq u hu v hvu]; exact hmiss_not (L u) (hL u))
    (by
      intro u hu v hvu hdeg2 e he hdir
      rw [hreq_eq u hu v hvu, Finset.mem_sdiff]
      have hunm : ¬ IsMarkedEdge G L N O u := fun hm => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hm⟩)
      have hLne : L u ≠ L e := fun heq => hunm ⟨(Finset.mem_sdiff.mp hu).1, v, e, hvu, hdeg2, he, hdir, heq⟩
      refine ⟨hmiss_in_other (L u) (L e) (hL u) (hL e) hLne, ?_⟩
      intro hmem
      obtain ⟨m, hm, hmeq⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_filter] at hm
      obtain ⟨w, hwm, hwe⟩ := hm.2
      have hw_ne_v : w ≠ v := by
        intro hwv; subst hwv
        have := hN w m u (Finset.mem_filter.mp hm.1).1 (Finset.mem_sdiff.mp hu).1 hwm hvu
        subst this; exact hunm (Finset.mem_filter.mp hm.1).2
      have hw_head : w = (O.dir e).2 := by
        change w ∈ G.ends e at hwe
        have hmem_s := Sym2.mem_iff.mp ((O.ends_eq e he) ▸ hwe)
        rcases hmem_s with h1 | h2
        · exact absurd (h1.trans hdir) hw_ne_v
        · exact h2
      have h_in : assign m ∈ L u :=
        hassignAvoid u (Finset.mem_sdiff.mp hu).1 hunm v hvu hdeg2 e he hdir m
          (Finset.mem_filter.mp hm.1).2 (hw_head ▸ hwm)
      rw [hmeq] at h_in
      exact hmiss_not (L u) (hL u) h_in)
    (by
      intro D hDO hc
      unfold CyclePassesParityTest; dsimp only
      have hlen : D.vs.length = D.es.length ∧ 2 ≤ D.es.length := by
        have := D.len_spec; simp [hc] at this; exact this
      intro hRD _
      let RD : Finset (Fin D.es.length) := Finset.univ.filter (fun i =>
        D.vs[i.1]'(by omega) ∈ Finset.univ.filter (fun v => G.degreeIn F v = 2 ∧ ∃ m ∈ N \ M, G.Inc v m))
      let imgL := (N.filter (fun u => ¬ IsMarkedEdge G L N O u ∧
        ∃ v ∈ D.vs, G.Inc v u ∧ G.degreeIn F v = 2)).image L
      have himg_le2 : imgL.card ≤ 2 := hcyc2 D hDO hc
      -- Show every requesting vertex on `D` has its `req` drawn from `imgL.image miss`, which has size ≤ 2!
      have hvals_in : ∀ idx : Fin (sortedReqList RD).length,
          req (D.vs[(cycleGapStart RD idx).1]'(by omega)) ∈ imgL.image miss := by
        intro idx
        have hmem_RD : cycleGapStart RD idx ∈ RD := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem idx.2)
        have hvF := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem_RD).2).2
        obtain ⟨hdeg2, u, hu, hvu⟩ := hvF
        rw [hreq_eq u hu _ hvu]
        refine Finset.mem_image.mpr ⟨L u, Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp hu).1, fun hm => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hm⟩),
           D.vs[(cycleGapStart RD idx).1]'(by omega), List.getElem_mem _, hvu, hdeg2⟩, rfl⟩, rfl⟩
      have hmiss_card : (imgL.image miss).card ≤ 2 := le_trans Finset.card_image_le himg_le2
      have htwo : ∃ a b : C, ∀ x ∈ imgL.image miss, x = a ∨ x = b := by
        by_cases h0 : (imgL.image miss).card = 0
        · exact ⟨Classical.arbitrary C, Classical.arbitrary C, fun x hx => by
            have := Finset.card_eq_zero.mp h0; simp [this] at hx⟩
        · by_cases h1 : (imgL.image miss).card = 1
          · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
            exact ⟨a, a, fun x hx => by rw [ha, Finset.mem_singleton] at hx; exact Or.inl hx⟩
          · have h2 : (imgL.image miss).card = 2 := by omega
            obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h2
            exact ⟨a, b, fun x hx => by rw [hab, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx⟩
      obtain ⟨a, b, hab⟩ := htwo
      have hk_pos : 1 ≤ (sortedReqList RD).length := by
        rw [sortedReqList_length]; exact Finset.card_pos.mpr hRD
      exact even_changes_of_two_values hk_pos
        (fun idx => req (D.vs[(cycleGapStart RD idx).1]'(by omega))) a b
        (fun idx => hab _ (hvals_in idx)))
  refine ⟨c, hcP, ?_⟩
  rintro v ⟨u, huN, hunm, hvu, hbad⟩
  have huU : u ∈ N \ M := Finset.mem_sdiff.mpr ⟨huN, fun hm => hunm (Finset.mem_filter.mp hm).2⟩
  have h1 := hloss u huU v hvu
  omega

end RequestsMain

/-!
## Theorem 49.1 (`z:thm:third`) and Corollary 49.2 (`z:cor:smaller`): Sharp Simultaneous One-Third Bounds
-/

section OneThirdBounds

variable {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]

-- `CClass` and `CClassTheta` are defined in `LocalListEdgeColouring.PaperDefs`.

/-- Unique colour `d_u ∈ L(u) \ X` when `|L(u)| = |X| = 3` and `|X \ L(u)| = 1`. -/
lemma unique_outside_X {X M : Finset C} (hX : X.card = 3) (hM : M.card = 3) (h1 : (X \ M).card = 1) :
    ∃ d : C, M \ X = {d} ∧ d ∈ M ∧ d ∉ X := by
  have hinter : (X ∩ M).card = 2 := by
    have := Finset.card_sdiff_add_card_inter X M; omega
  have hms : (M \ X).card = 1 := by
    have := Finset.card_sdiff_add_card_inter M X
    rw [Finset.inter_comm] at this; omega
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hms
  have hdm : d ∈ M \ X := by rw [hd]; simp
  rw [Finset.mem_sdiff] at hdm
  exact ⟨d, hd, hdm.1, hdm.2⟩

-- `tentPre` is defined in `LocalListEdgeColouring.PaperDefs`.

/-- Theorem 49.1 (`z:thm:third`, Part 1 — fixed admissible `θ`):
Given a common 3-element list `X` on all marks, active unmarked edges having `L(u) ≠ X` and
at least `min(2, |X \ L(u)|)` members of `X \ L(u)` in every degree-3 departure list, for any
admissible `θ ∈ X` (meaning every reduced list on `F` after tentatively assigning `θ` to marks
and `d_u` to `u ∈ 𝒞_θ` retains at least 2 colours), there exists a proper list colouring
retaining the tentative assignments whose bad edges all lie in `𝒞_θ`. -/
theorem theorem_67_1_third_theta (G : Multigraph V E) (L : E → Finset C)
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
  classical
  haveI : Nonempty C := ⟨θ⟩
  let F := Finset.univ \ N
  let Marks := N.filter (fun m => IsMarkedEdge G L N O m)
  let Mθ := Marks ∪ CClassTheta G L N O X θ
  let pre := tentPre G L N O X θ
  have hMθ_sub : Mθ ⊆ N := by
    intro e he; rw [Finset.mem_union] at he
    rcases he with h | h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1.1
  have hpreL : ∀ m ∈ Mθ, pre m ∈ L m := by
    intro m hm; rw [Finset.mem_union] at hm
    rcases hm with h | h
    · have hmk := (Finset.mem_filter.mp h).2
      simp only [pre, tentPre, if_pos hmk, hmarksX m hmk]; exact hθ
    · have hact := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2
      obtain ⟨d, _, hdM, hdX⟩ := unique_outside_X hX (hL m) h1
      have hne : (L m \ X).Nonempty := ⟨d, Finset.mem_sdiff.mpr ⟨hdM, hdX⟩⟩
      simp only [pre, tentPre, if_neg hact.2.1, dif_pos hne]
      exact (Finset.mem_sdiff.mp (Classical.choose_spec hne)).1
  have hpre_X : ∀ m ∈ Mθ, pre m ∈ X → pre m = θ := by
    intro m hm hmemX; rw [Finset.mem_union] at hm
    rcases hm with h | h
    · simp [pre, tentPre, (Finset.mem_filter.mp h).2]
    · exfalso
      have hact := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2
      obtain ⟨d, _, hdM, hdX⟩ := unique_outside_X hX (hL m) h1
      have hne : (L m \ X).Nonempty := ⟨d, Finset.mem_sdiff.mpr ⟨hdM, hdX⟩⟩
      simp only [pre, tentPre, if_neg hact.2.1, dif_pos hne] at hmemX
      exact (Finset.mem_sdiff.mp (Classical.choose_spec hne)).2 hmemX
  -- At every deg-3 end `v` of an uncoloured `u ∈ N \ Mθ`, pick a request in `(L e_v ∩ (X \ L u)).erase θ`!
  have hreq_ex : ∀ v, (G.degreeIn F v = 2 ∧ ∃ u ∈ N \ Mθ, G.Inc v u) →
      ∃ x ∈ X \ {θ}, ∀ u ∈ N \ Mθ, G.Inc v u → x ∉ L u ∧ ∀ e ∈ F, (O.dir e).1 = v → x ∈ L e := by
    intro v ⟨hdeg2, u, hu, hvu⟩
    have huN : u ∈ N := (Finset.mem_sdiff.mp hu).1
    have hunm : ¬ IsMarkedEdge G L N O u := fun hm => (Finset.mem_sdiff.mp hu).2
      (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨huN, hm⟩)))
    have hdeg3 : G.degree v = 3 := by
      -- `incEdges v = incEdgesIn F v ∪ {u}` (disjoint!)
      have hdisj : Disjoint (G.incEdgesIn F v) {u} := by
        rw [Finset.disjoint_singleton_right, Multigraph.mem_incEdgesIn]
        intro h; exact (Finset.mem_sdiff.mp h.1).2 huN
      have heq : G.incEdges v = G.incEdgesIn F v ∪ {u} := by
        ext e; simp only [Multigraph.mem_incEdges, Finset.mem_union, Multigraph.mem_incEdgesIn, Finset.mem_singleton]
        constructor
        · intro hve
          by_cases heN : e ∈ N
          · exact Or.inr (hN v e u heN huN hve hvu)
          · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heN⟩, hve⟩
        · rintro (⟨_, hve⟩ | rfl); exact hve; exact hvu
      unfold Multigraph.degree; rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
      unfold Multigraph.degreeIn at hdeg2; omega
    have huAct : IsActiveUnmarked G L N O u := ⟨huN, hunm, v, hvu, hdeg3⟩
    have ⟨hneX, hdep⟩ := hactive u huAct
    obtain ⟨_, ⟨e_v, hevF, hevDir⟩⟩ := O.deg_two_exists_in_out hdeg2
    have hRpos : 1 ≤ (X \ L u).card := by
      by_contra h0
      have hmt : X \ L u = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [Finset.sdiff_eq_empty_iff_subset] at hmt
      exact hneX (Finset.eq_of_subset_of_card_le hmt (by rw [hX, hL u])).symm
    have hcap := hdep v hvu hdeg2 e_v hevF hevDir
    have hex_x : ∃ x ∈ L e_v ∩ (X \ L u), x ≠ θ := by
      by_cases h1 : (X \ L u).card = 1
      · have hpos : 0 < (L e_v ∩ (X \ L u)).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        refine ⟨x, hx, ?_⟩
        intro hxθ; subst hxθ
        have hxS : X \ L u = {x} := by
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
          have hxm := (Finset.mem_inter.mp hx).2
          rw [hy, Finset.mem_singleton] at hxm; subst hxm; exact hy
        apply (Finset.mem_sdiff.mp hu).2
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huAct, h1⟩, hxS⟩))
      · have h2 : 2 ≤ (L e_v ∩ (X \ L u)).card := by omega
        have hpos : 0 < ((L e_v ∩ (X \ L u)).erase θ).card := by
          have := Finset.pred_card_le_card_erase (s := L e_v ∩ (X \ L u)) (a := θ); omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_erase] at hx
        exact ⟨x, hx.2, hx.1⟩
    obtain ⟨x, hx, hxθ⟩ := hex_x
    rw [Finset.mem_inter, Finset.mem_sdiff] at hx
    refine ⟨x, Finset.mem_sdiff.mpr ⟨hx.2.1, Finset.mem_singleton.not.mpr hxθ⟩, ?_⟩
    intro u' hu' hvu'
    have hu'eq : u' = u := hN v u' u (Finset.mem_sdiff.mp hu').1 huN hvu' hvu
    subst hu'eq
    refine ⟨hx.2.2, fun e he hdir => ?_⟩
    have hee : e = e_v := O.out_unique he hevF hdir hevDir
    subst hee; exact hx.1
  let req : V → C := fun v =>
    if h : G.degreeIn F v = 2 ∧ ∃ u ∈ N \ Mθ, G.Inc v u then Classical.choose (hreq_ex v h)
    else Classical.arbitrary C
  -- `X \ {θ}` has size 2, say `{a, b}`!
  have hX2 : (X \ {θ}).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hθ), hX, Finset.card_singleton]
  obtain ⟨a, b, _, hXab⟩ := Finset.card_eq_two.mp hX2
  obtain ⟨c, hcP, hcPre, hloss⟩ := extend_precolored_matching G L hL N Mθ hN hMθ_sub O heven pre hpreL hadm req
    (by
      intro u hu v hvu hdeg2
      have h : G.degreeIn F v = 2 ∧ ∃ u' ∈ N \ Mθ, G.Inc v u' := ⟨hdeg2, u, hu, hvu⟩
      simp only [req, dif_pos h]
      exact ((Classical.choose_spec (hreq_ex v h)).2 u hu hvu).1)
    (by
      intro u hu v hvu hdeg2 e he hdir
      have h : G.degreeIn F v = 2 ∧ ∃ u' ∈ N \ Mθ, G.Inc v u' := ⟨hdeg2, u, hu, hvu⟩
      simp only [req, dif_pos h]
      have hspec := Classical.choose_spec (hreq_ex v h)
      rw [Finset.mem_sdiff]
      refine ⟨(hspec.2 u hu hvu).2 e he hdir, ?_⟩
      intro hmem
      obtain ⟨m, hm, hmeq⟩ := Finset.mem_image.mp hmem
      have hmemX : Classical.choose (hreq_ex v h) ∈ X := (Finset.mem_sdiff.mp hspec.1).1
      have hneθ : Classical.choose (hreq_ex v h) ≠ θ := Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hspec.1).2
      have hm_eq_θ := hpre_X m (Finset.mem_filter.mp hm).1 (hmeq.symm ▸ hmemX)
      exact hneθ (hmeq ▸ hm_eq_θ))
    (by
      intro D hDO hc
      unfold CyclePassesParityTest; dsimp only
      have hlen : D.vs.length = D.es.length ∧ 2 ≤ D.es.length := by
        have := D.len_spec; simp [hc] at this; exact this
      intro hRD _
      let RD : Finset (Fin D.es.length) := Finset.univ.filter (fun i =>
        D.vs[i.1]'(by omega) ∈ Finset.univ.filter (fun v => G.degreeIn F v = 2 ∧ ∃ m ∈ N \ Mθ, G.Inc v m))
      have hk_pos : 1 ≤ (sortedReqList RD).length := by
        rw [sortedReqList_length]; exact Finset.card_pos.mpr hRD
      apply even_changes_of_two_values hk_pos
        (fun idx => req (D.vs[(cycleGapStart RD idx).1]'(by omega))) a b
      intro idx
      have hmem_RD : cycleGapStart RD idx ∈ RD := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem idx.2)
      have hv := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem_RD).2).2
      simp only [req, dif_pos hv]
      have hmem := (Classical.choose_spec (hreq_ex _ hv)).1
      have hmem' : Classical.choose (hreq_ex _ hv) ∈ ({a, b} : Finset C) := hXab ▸ hmem
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem'
      exact hmem')
  refine ⟨c, hcP, ?_, ?_, ?_⟩
  · intro m hm
    have hmMθ : m ∈ Mθ := Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hm.1, hm⟩))
    rw [hcPre m hmMθ]; simp [pre, tentPre, hm]
  · intro u hu
    have huMθ : u ∈ Mθ := Finset.mem_union.mpr (Or.inr hu)
    rw [hcPre u huMθ]
    have hact := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.2
    obtain ⟨d, _, hdM, hdX⟩ := unique_outside_X hX (hL u) h1
    have hne : (L u \ X).Nonempty := ⟨d, Finset.mem_sdiff.mpr ⟨hdM, hdX⟩⟩
    simp only [pre, tentPre, if_neg hact.2.1, dif_pos hne]
    exact Classical.choose_spec hne
  · intro u ⟨huN, hunm, v, hvu, hbad⟩
    by_contra hnotC
    have huU : u ∈ N \ Mθ := Finset.mem_sdiff.mpr ⟨huN, by
      rw [Finset.mem_union]; push Not
      exact ⟨fun hm => hunm (Finset.mem_filter.mp hm).2, hnotC⟩⟩
    have h1 := hloss u huU v hvu
    omega

/-- Helper: each bad end lies on an unmarked bad edge, so `badEnds.card ≤ 2 * badEdges.card`. -/
lemma badEnds_le_two_mul_badEdges (G : Multigraph V E) (L : E → Finset C) (N : Finset E)
    (hN : G.IsMatching N) (O : OrientedSubgraph G (Finset.univ \ N)) (c : E → C) :
    (Finset.univ.filter (fun v => IsBadEnd G L N O c v)).card ≤
      2 * (Finset.univ.filter (fun m => IsBadEdge G L N O c m)).card := by
  classical
  let badEnds := Finset.univ.filter (fun v => IsBadEnd G L N O c v)
  let badEdges := Finset.univ.filter (fun m => IsBadEdge G L N O c m)
  -- Each `m ∈ badEdges` has at most 2 endpoints in `badEnds`, and every `v ∈ badEnds` is an endpoint of some `m ∈ badEdges`!
  have hsub : badEnds ⊆ badEdges.biUnion (fun m => (G.ends m).toFinset) := by
    intro v hv
    obtain ⟨m, hmN, hunm, hvm, h2⟩ := (Finset.mem_filter.mp hv).2
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmN, hunm, v, hvm, h2⟩, ?_⟩
    exact Sym2.mem_toFinset.mpr hvm
  calc badEnds.card
      ≤ (badEdges.biUnion (fun m => (G.ends m).toFinset)).card := Finset.card_le_card hsub
    _ ≤ ∑ m ∈ badEdges, (G.ends m).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ badEdges, 2 := Finset.sum_le_sum (fun m _ => by
        obtain ⟨u, w, hend⟩ := G.exists_ends m
        rw [hend, Sym2.toFinset_mk_eq]
        exact le_trans (Finset.card_insert_le _ _) (by simp))
    _ = 2 * badEdges.card := by simp [mul_comm]

/-- Theorem 49.1 (`z:thm:third`, Part 2 — simultaneous one-third bounds):
If all three colours `θ ∈ X` are admissible, then for `r = |𝒞| / 3`, a single proper list
colouring simultaneously has at most `r` bad edges and at most `2r` bad ends. -/
theorem theorem_67_1_third_bounds (G : Multigraph V E) (L : E → Finset C)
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
  classical
  -- The three sets `CClassTheta θ` (`θ ∈ X`) partition `CClass`!
  have hdisj : Set.PairwiseDisjoint (X : Set C) (fun θ => CClassTheta G L N O X θ) := by
    intro θ₁ _ θ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    exact hne (Finset.singleton_injective (e1.symm.trans e2))
  have hbiu : X.biUnion (fun θ => CClassTheta G L N O X θ) = CClass G L N O X := by
    ext u
    simp only [Finset.mem_biUnion, CClassTheta, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hu, _⟩; exact hu
    · intro hu
      have h1 := (Finset.mem_filter.mp hu).2.2
      obtain ⟨θ, hθ⟩ := Finset.card_eq_one.mp h1
      have hθX : θ ∈ X := (Finset.mem_sdiff.mp (by rw [hθ]; simp : θ ∈ X \ L u)).1
      exact ⟨θ, hθX, hu, hθ⟩
  have hsum : ∑ θ ∈ X, (CClassTheta G L N O X θ).card = (CClass G L N O X).card := by
    rw [← Finset.card_biUnion hdisj, hbiu]
  -- By pigeonhole, some `θ ∈ X` has `(CClassTheta θ).card ≤ (CClass).card / 3`!
  have hex_min : ∃ θ ∈ X, (CClassTheta G L N O X θ).card ≤ (CClass G L N O X).card / 3 := by
    by_contra hno; push Not at hno
    have hge : ∑ θ ∈ X, ((CClass G L N O X).card / 3 + 1) ≤ ∑ θ ∈ X, (CClassTheta G L N O X θ).card :=
      Finset.sum_le_sum (fun θ hθ => by have := hno θ hθ; omega)
    rw [Finset.sum_const, hX, smul_eq_mul, hsum] at hge
    omega
  obtain ⟨θ, hθX, hθle⟩ := hex_min
  obtain ⟨c, hcP, _, _, hbad_sub⟩ := theorem_67_1_third_theta G L hL N hN O heven X hX hmarksX hactive θ hθX (hadmAll θ hθX)
  have hbad_le : (Finset.univ.filter (fun m => IsBadEdge G L N O c m)).card ≤ (CClass G L N O X).card / 3 :=
    le_trans (Finset.card_le_card (fun u hu => hbad_sub u (Finset.mem_filter.mp hu).2)) hθle
  have hends_le : (Finset.univ.filter (fun v => IsBadEnd G L N O c v)).card ≤ 2 * ((CClass G L N O X).card / 3) :=
    le_trans (badEnds_le_two_mul_badEdges G L N hN O c) (Nat.mul_le_mul_left 2 hbad_le)
  exact ⟨c, hcP, hbad_le, hends_le⟩

/-- Corollary 49.2 (`z:cor:smaller`): Reducing the set of possible bad edges to a closed subset
`S_θ ⊆ 𝒞_θ` (where every uncoloured edge `u ∈ 𝒞_θ \ S_θ` has its degree-3 departure lists
untouched by the precolouring of marks and `S_θ`). -/
theorem corollary_67_2_smaller (G : Multigraph V E) (L : E → Finset C)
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
  classical
  have hsingle : ∀ θ ∈ X, ∃ c : E → C, G.IsProperListColoring L c ∧
      ∀ u, IsBadEdge G L N O c u → u ∈ S θ := by
    intro θ hθ
    haveI : Nonempty C := ⟨θ⟩
    let F := Finset.univ \ N
    let Marks := N.filter (fun m => IsMarkedEdge G L N O m)
    let Mθ := Marks ∪ S θ
    let pre := tentPre G L N O X θ
    let L' : E → Finset C := fun e => L e \ (Mθ.filter (fun m => ∃ v, G.Inc v m ∧ G.Inc v e)).image pre
    have hMθ_sub : Mθ ⊆ N := by
      intro e he; rw [Finset.mem_union] at he
      rcases he with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hSsub θ hθ h)).1).2.1.1
    have hpreL : ∀ m ∈ Mθ, pre m ∈ L m := by
      intro m hm; rw [Finset.mem_union] at hm
      rcases hm with h | h
      · have hmk := (Finset.mem_filter.mp h).2
        simp only [pre, tentPre, if_pos hmk, hmarksX m hmk]; exact hθ
      · have hC := hSsub θ hθ h
        have hact := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.1
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.2
        obtain ⟨d, _, hdM, hdX⟩ := unique_outside_X hX (hL m) h1
        have hne : (L m \ X).Nonempty := ⟨d, Finset.mem_sdiff.mpr ⟨hdM, hdX⟩⟩
        simp only [pre, tentPre, if_neg hact.2.1, dif_pos hne]
        exact (Finset.mem_sdiff.mp (Classical.choose_spec hne)).1
    have hpre_X : ∀ m ∈ Mθ, pre m ∈ X → pre m = θ := by
      intro m hm hmemX; rw [Finset.mem_union] at hm
      rcases hm with h | h
      · simp [pre, tentPre, (Finset.mem_filter.mp h).2]
      · exfalso
        have hC := hSsub θ hθ h
        have hact := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.1
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.2
        obtain ⟨d, _, hdM, hdX⟩ := unique_outside_X hX (hL m) h1
        have hne : (L m \ X).Nonempty := ⟨d, Finset.mem_sdiff.mpr ⟨hdM, hdX⟩⟩
        simp only [pre, tentPre, if_neg hact.2.1, dif_pos hne] at hmemX
        exact (Finset.mem_sdiff.mp (Classical.choose_spec hne)).2 hmemX
    -- At deg-3 ends of `u ∈ CClassTheta θ \ S θ`, request `θ` (which lies in an intact 3-element reduced list `L' e_v`!);
    -- at all other `u ∈ N \ Mθ`, request a member of `X \ {θ}` as in `theorem_67_1_third_theta`!
    have hreq_ex : ∀ v, (G.degreeIn F v = 2 ∧ ∃ u ∈ N \ Mθ, G.Inc v u) →
        ∃ x ∈ X, ∀ u ∈ N \ Mθ, G.Inc v u →
          x ∉ L u ∧
          (∀ e ∈ F, (O.dir e).1 = v → x ∈ L' e) ∧
          (x = θ → ∀ e ∈ F, (O.dir e).1 = v → (L' e).card = 3) := by
      intro v ⟨hdeg2, u, hu, hvu⟩
      have huN : u ∈ N := (Finset.mem_sdiff.mp hu).1
      have hunm : ¬ IsMarkedEdge G L N O u := fun hm => (Finset.mem_sdiff.mp hu).2
        (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨huN, hm⟩)))
      have hdeg3 : G.degree v = 3 := by
        have hdisj : Disjoint (G.incEdgesIn F v) {u} := by
          rw [Finset.disjoint_singleton_right, Multigraph.mem_incEdgesIn]
          intro h; exact (Finset.mem_sdiff.mp h.1).2 huN
        have heq : G.incEdges v = G.incEdgesIn F v ∪ {u} := by
          ext e; simp only [Multigraph.mem_incEdges, Finset.mem_union, Multigraph.mem_incEdgesIn, Finset.mem_singleton]
          constructor
          · intro hve
            by_cases heN : e ∈ N
            · exact Or.inr (hN v e u heN huN hve hvu)
            · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heN⟩, hve⟩
          · rintro (⟨_, hve⟩ | rfl); exact hve; exact hvu
        unfold Multigraph.degree; rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
        unfold Multigraph.degreeIn at hdeg2; omega
      have huAct : IsActiveUnmarked G L N O u := ⟨huN, hunm, v, hvu, hdeg3⟩
      have ⟨hneX, hdep⟩ := hactive u huAct
      obtain ⟨_, ⟨e_v, hevF, hevDir⟩⟩ := O.deg_two_exists_in_out hdeg2
      by_cases huC : u ∈ CClassTheta G L N O X θ
      · have huDiff : u ∈ CClassTheta G L N O X θ \ S θ :=
          Finset.mem_sdiff.mpr ⟨huC, fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union.mpr (Or.inr h))⟩
        have hcap := hdep v hvu hdeg2 e_v hevF hevDir
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp huC).1).2.2
        have hθeq : X \ L u = {θ} := (Finset.mem_filter.mp huC).2
        have hθ_in_e : θ ∈ L e_v := by
          have hpos : 0 < (L e_v ∩ (X \ L u)).card := by omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
          rw [Finset.mem_inter, hθeq, Finset.mem_singleton] at hy
          exact hy.2 ▸ hy.1
        have hθ_not_u : θ ∉ L u := (Finset.mem_sdiff.mp (by rw [hθeq]; simp : θ ∈ X \ L u)).2
        have hintact := hSclosed θ hθ u huDiff v hvu hdeg2 e_v hevF hevDir
        have hL'eq : L' e_v = L e_v := by
          ext y; simp only [L', Finset.mem_sdiff, and_iff_left_iff_imp]
          intro hy hy2
          have : y ∈ L e_v ∩ (Mθ.filter (fun m => ∃ w, G.Inc w m ∧ G.Inc w e_v)).image pre :=
            Finset.mem_inter.mpr ⟨hy, hy2⟩
          rw [hintact] at this; simp at this
        refine ⟨θ, hθ, fun u' hu' hvu' => ?_⟩
        have hu'eq : u' = u := hN v u' u (Finset.mem_sdiff.mp hu').1 huN hvu' hvu
        subst hu'eq
        refine ⟨hθ_not_u, fun e he hdir => ?_, fun _ e he hdir => ?_⟩
        · have hee : e = e_v := O.out_unique he hevF hdir hevDir
          subst hee; rw [hL'eq]; exact hθ_in_e
        · have hee : e = e_v := O.out_unique he hevF hdir hevDir
          subst hee; rw [hL'eq, hL e]
      · -- Same as `theorem_67_1_third_theta`: pick `x ∈ (L e_v ∩ (X \ L u))` with `x ≠ θ`!
        have hRpos : 1 ≤ (X \ L u).card := by
          by_contra h0
          have hmt : X \ L u = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [Finset.sdiff_eq_empty_iff_subset] at hmt
          exact hneX (Finset.eq_of_subset_of_card_le hmt (by rw [hX, hL u])).symm
        have hcap := hdep v hvu hdeg2 e_v hevF hevDir
        have hex_x : ∃ x ∈ L e_v ∩ (X \ L u), x ≠ θ := by
          by_cases h1 : (X \ L u).card = 1
          · have hpos : 0 < (L e_v ∩ (X \ L u)).card := by omega
            obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
            refine ⟨x, hx, ?_⟩
            intro hxθ; subst hxθ
            have hxS : X \ L u = {x} := by
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
              have hxm := (Finset.mem_inter.mp hx).2
              rw [hy, Finset.mem_singleton] at hxm; subst hxm; exact hy
            exact huC (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huAct, h1⟩, hxS⟩)
          · have h2 : 2 ≤ (L e_v ∩ (X \ L u)).card := by omega
            have hpos : 0 < ((L e_v ∩ (X \ L u)).erase θ).card := by
              have := Finset.pred_card_le_card_erase (s := L e_v ∩ (X \ L u)) (a := θ); omega
            obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
            rw [Finset.mem_erase] at hx
            exact ⟨x, hx.2, hx.1⟩
        obtain ⟨x, hx, hxθ⟩ := hex_x
        rw [Finset.mem_inter, Finset.mem_sdiff] at hx
        refine ⟨x, hx.2.1, fun u' hu' hvu' => ?_⟩
        have hu'eq : u' = u := hN v u' u (Finset.mem_sdiff.mp hu').1 huN hvu' hvu
        subst hu'eq
        refine ⟨hx.2.2, fun e he hdir => ?_, fun h => absurd h hxθ⟩
        have hee : e = e_v := O.out_unique he hevF hdir hevDir
        subst hee
        rw [Finset.mem_sdiff]
        refine ⟨hx.1, fun hmem => ?_⟩
        obtain ⟨m, hm, hmeq⟩ := Finset.mem_image.mp hmem
        exact hxθ (hmeq ▸ hpre_X m (Finset.mem_filter.mp hm).1 (hmeq.symm ▸ hx.2.1))
    let req : V → C := fun v =>
      if h : G.degreeIn F v = 2 ∧ ∃ u ∈ N \ Mθ, G.Inc v u then Classical.choose (hreq_ex v h)
      else Classical.arbitrary C
    have hX2 : (X \ {θ}).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hθ), hX, Finset.card_singleton]
    obtain ⟨a, b, _, hXab⟩ := Finset.card_eq_two.mp hX2
    obtain ⟨c, hcP, _, hloss⟩ := extend_precolored_matching G L hL N Mθ hN hMθ_sub O heven pre hpreL (hSred2 θ hθ) req
      (fun u hu v hvu hdeg2 => by
        have h : G.degreeIn F v = 2 ∧ ∃ u' ∈ N \ Mθ, G.Inc v u' := ⟨hdeg2, u, hu, hvu⟩
        simp only [req, dif_pos h]; exact ((Classical.choose_spec (hreq_ex v h)).2 u hu hvu).1)
      (fun u hu v hvu hdeg2 e he hdir => by
        have h : G.degreeIn F v = 2 ∧ ∃ u' ∈ N \ Mθ, G.Inc v u' := ⟨hdeg2, u, hu, hvu⟩
        simp only [req, dif_pos h]; exact ((Classical.choose_spec (hreq_ex v h)).2 u hu hvu).2.1 e he hdir)
      (by
        intro D hDO hc
        unfold CyclePassesParityTest; dsimp only
        have hlen : D.vs.length = D.es.length ∧ 2 ≤ D.es.length := by
          have := D.len_spec; simp [hc] at this; exact this
        intro hRD hAllRigid
        let RD : Finset (Fin D.es.length) := Finset.univ.filter (fun i =>
          D.vs[i.1]'(by omega) ∈ Finset.univ.filter (fun v => G.degreeIn F v = 2 ∧ ∃ m ∈ N \ Mθ, G.Inc v m))
        let k := (sortedReqList RD).length
        have hk_pos : 1 ≤ k := by dsimp [k]; rw [sortedReqList_length]; exact Finset.card_pos.mpr hRD
        -- On a cycle with ALL gaps rigid: if ANY request is `θ`, its departure has `|(L' e)| = 3`,
        -- so that rigid gap CANNOT be Case 2 (`|P| = 2`), hence MUST be Case 1 (`d = 1` and next request = `θ`)!
        -- By induction around the cycle, ALL requests equal `θ`, giving 0 changes (even)!
        -- Otherwise NO request equals `θ`, so all requests lie in `X \ {θ} = {a, b}`, giving even changes!
        by_cases hhasθ : ∃ idx : Fin k, req (D.vs[(cycleGapStart RD idx).1]'(by omega)) = θ
        · have hstep_θ : ∀ idx : Fin k,
              req (D.vs[(cycleGapStart RD idx).1]'(by omega)) = θ →
              req (D.vs[(cycleGapStop RD hRD idx).1]'(by omega)) = θ := by
            intro idx hidxθ
            have hrig := hAllRigid idx
            rcases hrig with ⟨_, heq⟩ | ⟨P, hP2, hLP, _, _⟩
            · exact heq.symm.trans hidxθ
            · exfalso
              have hmem_RD : cycleGapStart RD idx ∈ RD := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem idx.2)
              have hv := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem_RD).2).2
              have ⟨_, u, hu, hvu⟩ := hv
              have hspec := Classical.choose_spec (hreq_ex _ hv)
              have hreq_eq_ch : req (D.vs[(cycleGapStart RD idx).1]'(by omega)) = Classical.choose (hreq_ex _ hv) := by
                simp only [req, dif_pos hv]
              have hcard3 := (hspec.2 u hu hvu).2.2 (hreq_eq_ch.symm.trans hidxθ)
                (D.es[(cycleGapStart RD idx).1]'(cycleGapStart RD idx).2)
                (D.es_subset _ (List.getElem_mem _)) (congrArg Prod.fst (hDO _ _))
              have hP0 := hLP ⟨0, cycleGapLen_pos hlen.2 RD hRD idx⟩
              simp only [cycleGapLists, Nat.add_zero] at hP0
              have hmod : (cycleGapStart RD idx).1 % D.es.length = (cycleGapStart RD idx).1 :=
                Nat.mod_eq_of_lt (cycleGapStart RD idx).2
              have hP0' : L' (D.es[(cycleGapStart RD idx).1 % D.es.length]'(Nat.mod_lt _ (by omega))) = P := hP0
              simp only [hmod] at hP0'
              rw [hP0', hP2] at hcard3; omega
          obtain ⟨idx₀, hidx₀⟩ := hhasθ
          have hall_θ : ∀ t : ℕ, req (D.vs[(cycleGapStart RD ⟨(idx₀.1 + t) % k, Nat.mod_lt _ hk_pos⟩).1]'(by omega)) = θ := by
            intro t; induction t with
            | zero => simpa [Nat.mod_eq_of_lt idx₀.2] using hidx₀
            | succ r ihr =>
                have hs := hstep_θ ⟨(idx₀.1 + r) % k, Nat.mod_lt _ hk_pos⟩ ihr
                have hmod : ((idx₀.1 + r) % k + 1) % (sortedReqList RD).length = (idx₀.1 + (r + 1)) % k := by
                  change ((idx₀.1 + r) % k + 1) % k = (idx₀.1 + (r + 1)) % k
                  have h1 := Nat.ModEq.add_right 1 (Nat.mod_modEq (idx₀.1 + r) k)
                  rw [Nat.ModEq] at h1; rw [h1]; ring_nf
                simpa [cycleGapStop, cycleGapStart, hmod] using hs
          have hall : ∀ idx : Fin k, req (D.vs[(cycleGapStart RD idx).1]'(by omega)) = θ := by
            intro idx
            have ht := hall_θ (idx.1 + k - idx₀.1)
            have hmod : (idx₀.1 + (idx.1 + k - idx₀.1)) % k = idx.1 := by
              have h1 : idx₀.1 + (idx.1 + k - idx₀.1) = idx.1 + k := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt idx.2]
            simpa [hmod] using ht
          apply even_changes_of_two_values hk_pos
            (fun idx => req (D.vs[(cycleGapStart RD idx).1]'(by omega))) θ θ
            (fun idx => Or.inl (hall idx))
        · push Not at hhasθ
          apply even_changes_of_two_values hk_pos
            (fun idx => req (D.vs[(cycleGapStart RD idx).1]'(by omega))) a b
          intro idx
          have hmem_RD : cycleGapStart RD idx ∈ RD := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem idx.2)
          have hv := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem_RD).2).2
          have hne := hhasθ idx
          simp only [req, dif_pos hv] at hne ⊢
          have hmemX : Classical.choose (hreq_ex _ hv) ∈ X := (Classical.choose_spec (hreq_ex _ hv)).1
          have hmemS : Classical.choose (hreq_ex _ hv) ∈ X \ {θ} :=
            Finset.mem_sdiff.mpr ⟨hmemX, Finset.mem_singleton.not.mpr hne⟩
          rw [hXab, Finset.mem_insert, Finset.mem_singleton] at hmemS
          exact hmemS)
    refine ⟨c, hcP, ?_⟩
    intro u ⟨huN, hunm, v, hvu, hbad⟩
    by_contra hnotS
    have huU : u ∈ N \ Mθ := Finset.mem_sdiff.mpr ⟨huN, by
      rw [Finset.mem_union]; push Not
      exact ⟨fun hm => hunm (Finset.mem_filter.mp hm).2, hnotS⟩⟩
    have h1 := hloss u huU v hvu
    omega
  refine ⟨hsingle, ?_⟩
  have hex_min : ∃ θ ∈ X, (S θ).card ≤ (∑ θ' ∈ X, (S θ').card) / 3 := by
    by_contra hno; push Not at hno
    have hge : ∑ θ ∈ X, ((∑ θ' ∈ X, (S θ').card) / 3 + 1) ≤ ∑ θ ∈ X, (S θ).card :=
      Finset.sum_le_sum (fun θ hθ => by have := hno θ hθ; omega)
    rw [Finset.sum_const, hX, smul_eq_mul] at hge
    omega
  obtain ⟨θ, hθX, hθle⟩ := hex_min
  obtain ⟨c, hcP, hbad_sub⟩ := hsingle θ hθX
  have hbad_le : (Finset.univ.filter (fun m => IsBadEdge G L N O c m)).card ≤ (∑ θ' ∈ X, (S θ').card) / 3 :=
    le_trans (Finset.card_le_card (fun u hu => hbad_sub u (Finset.mem_filter.mp hu).2)) hθle
  have hends_le : (Finset.univ.filter (fun v => IsBadEnd G L N O c v)).card ≤ 2 * ((∑ θ' ∈ X, (S θ').card) / 3) :=
    le_trans (badEnds_le_two_mul_badEdges G L N hN O c) (Nat.mul_le_mul_left 2 hbad_le)
  exact ⟨c, hcP, hbad_le, hends_le⟩

end OneThirdBounds

end LocalListEdgeColouring
