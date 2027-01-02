-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalListEdgeColouring.PartI_Distinct
public import LocalListEdgeColouring.PaperDefs

import Mathlib.Tactic

@[expose] public section

namespace LocalListEdgeColouring

/-!
# Part VIII (Sections 47 & 49): Exact Request Parity Test and Sharp One-Third Bounds

Proves:
- `GapValidTrans`, `rigid_gap_trans`, `nonrigid_gap_common_out`
- `cycle_requests_iff` (exact iff parity characterization on a single directed even cycle)
- `proposition_65_1_requests` (Proposition `z:prop:requests`)
- `corollary_65_2_slots` (Corollary `z:cor:slots`)
- `theorem_67_1_third_bounds` (Theorem `z:thm:third`)
- `corollary_67_2_smaller` (Corollary `z:cor:smaller`)
-/

section GapCalculus

variable {C : Type*} [DecidableEq C]

-- `IsRigidGap` and `GapValidTrans` are defined in `LocalListEdgeColouring.PaperDefs`.

/-- Helper: greedily extend a starting colour `x ∈ L 0` along a path of length `d ≥ 1`
with lists of size ≥ 2. -/
lemma greedy_walk_from (d : ℕ) (hd : 1 ≤ d) (L : Fin d → Finset C)
    (hL : ∀ j, 2 ≤ (L j).card) (x : C) (hx : x ∈ L ⟨0, by omega⟩) :
    ∃ c : Fin d → C,
      (∀ j, c j ∈ L j) ∧
      (∀ j (hj : j + 1 < d), c ⟨j, by omega⟩ ≠ c ⟨j + 1, hj⟩) ∧
      c ⟨0, by omega⟩ = x := by
  classical
  let req : Fin d → C := fun j =>
    if j.1 = 0 then x else Classical.choose (Finset.card_pos.mp (by have := hL j; omega : 0 < (L j).card))
  have hreq : ∀ j, req j ∈ L j := by
    intro j; simp only [req]; split_ifs with h
    · have : j = ⟨0, by omega⟩ := Fin.ext h; rw [this]; exact hx
    · exact Classical.choose_spec (Finset.card_pos.mp (by have := hL j; omega : 0 < (L j).card))
  obtain ⟨c, hcL, hcP, hc0, _⟩ := path_runs_exists d L req hL hreq
  refine ⟨c, hcL, hcP, ?_⟩
  simpa [req] using hc0 (by omega)

/-- On a rigid gap, every valid colouring uniquely determines `outBit = xor inBit ((d + [a ≠ b]) % 2 == 1)`. -/
lemma rigid_gap_trans (d : ℕ) (hd : 1 ≤ d) (L : Fin d → Finset C) (a b : C)
    (hL : ∀ j, 2 ≤ (L j).card) (ha : a ∈ L ⟨0, by omega⟩)
    (hrigid : IsRigidGap d L a b) (inBit outBit : Bool) :
    GapValidTrans d hd L a b inBit outBit ↔
      outBit = xor inBit (decide ((d + if a = b then 0 else 1) % 2 = 1)) := by
  classical
  rcases hrigid with ⟨rfl, rfl⟩ | ⟨P, hP2, hLP, haP, hbP⟩
  · -- Case 1: `d = 1` and `a = b`.
    constructor
    · rintro ⟨c, _, _, h0, hout⟩
      cases inBit <;> cases outBit <;> simp_all
    · intro heq
      cases inBit
      · simp only [↓reduceIte, Nat.add_zero, Nat.one_mod, decide_true, Bool.xor_true, Bool.not_false] at heq
        subst heq
        refine ⟨fun _ => a, ?_, fun _ hj => by omega, rfl, by simp⟩
        intro j; have : j = ⟨0, by omega⟩ := Fin.ext (by omega); rw [this]; exact ha
      · simp only [↓reduceIte, Nat.add_zero, Nat.one_mod, decide_true, Bool.xor_true, Bool.not_true] at heq
        subst heq
        have hpos : 0 < ((L ⟨0, by omega⟩).erase a).card := by
          have := Finset.pred_card_le_card_erase (s := L ⟨0, by omega⟩) (a := a)
          have := hL ⟨0, by omega⟩; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_erase] at hx
        refine ⟨fun _ => x, ?_, fun _ hj => by omega, hx.1, by simp [hx.1]⟩
        intro j; have : j = ⟨0, by omega⟩ := Fin.ext (by omega); rw [this]; exact hx.2
  · -- Case 2: All lists equal a 2-element pair `P = {a, a'}` containing both `a` and `b`.
    obtain ⟨u, v, huv, hPeq⟩ := Finset.card_eq_two.mp hP2
    have haP' : a = u ∨ a = v := by rw [hPeq] at haP; simpa using haP
    -- Define the unique other element `a'` of `P`!
    let a' : C := if a = u then v else u
    have ha'_ne : a' ≠ a := by rcases haP' with rfl | rfl <;> simp [a', huv, huv.symm]
    have hPpair : P = {a, a'} := by
      rcases haP' with rfl | rfl
      · simp [hPeq, a']
      · rw [hPeq]; simp [a', huv.symm]; ext x; simp [or_comm]
    have hbP' : b = a ∨ b = a' := by rw [hPpair] at hbP; simpa using hbP
    -- Helper: any proper colouring of a path of `P = {a, a'}` strictly alternates!
    have halt_unique : ∀ (c : Fin d → C), (∀ j, c j ∈ L j) →
        (∀ j (hj : j + 1 < d), c ⟨j, by omega⟩ ≠ c ⟨j + 1, hj⟩) →
        ∀ j (hj : j < d), c ⟨j, hj⟩ = if j % 2 = 0 then c ⟨0, by omega⟩
          else (if c ⟨0, by omega⟩ = a then a' else a) := by
      intro c hcL hcP j
      induction j with
      | zero => intro _; simp
      | succ k ihk =>
          intro hk
          have hmem0 : c ⟨0, by omega⟩ = a ∨ c ⟨0, by omega⟩ = a' := by
            have := hcL ⟨0, by omega⟩; rw [hLP, hPpair] at this; simpa using this
          have hmemk : c ⟨k + 1, hk⟩ = a ∨ c ⟨k + 1, hk⟩ = a' := by
            have := hcL ⟨k + 1, hk⟩; rw [hLP, hPpair] at this; simpa using this
          have hne := hcP k hk
          rw [ihk (by omega)] at hne
          rcases hmem0 with h0 | h0 <;> rcases hmemk with h1 | h1 <;>
            by_cases hp : k % 2 = 0 <;> simp_all <;> omega
    constructor
    · rintro ⟨c, hcL, hcP, h0, hout⟩
      have hmem0 : c ⟨0, by omega⟩ = a ∨ c ⟨0, by omega⟩ = a' := by
        have := hcL ⟨0, by omega⟩; rw [hLP, hPpair] at this; simpa using this
      have hc0 : c ⟨0, by omega⟩ = if inBit then a' else a := by
        cases inBit
        · simpa using h0
        · simp only [↓reduceIte] at h0 ⊢
          rcases hmem0 with h | h
          · exact absurd h h0
          · exact h
      have hlast := halt_unique c hcL hcP (d - 1) (by omega)
      rw [hc0] at hlast
      cases inBit <;> rcases hbP' with hb | hb <;> subst b <;> by_cases hdpar : (d - 1) % 2 = 0
      · have h1 : d % 2 = 1 := by omega
        have hc : c ⟨d - 1, by omega⟩ = a := by simpa [hdpar] using hlast
        have ho : outBit = true := hout.mp hc
        simp [ho, h1]
      · have h1 : d % 2 = 0 := by omega
        have hc : c ⟨d - 1, by omega⟩ = a' := by simpa [hdpar] using hlast
        have ho : outBit = false := by
          cases ho' : outBit
          · rfl
          · exact absurd (hout.mpr ho') (by rw [hc]; exact ha'_ne)
        simp [ho, h1]
      · have h1 : (d + 1) % 2 = 0 := by omega
        have hc : c ⟨d - 1, by omega⟩ = a := by simpa [hdpar] using hlast
        have ho : outBit = false := by
          cases ho' : outBit
          · rfl
          · exact absurd (hout.mpr ho') (by rw [hc]; exact ha'_ne.symm)
        simp [ho, h1, ha'_ne.symm]
      · have h1 : (d + 1) % 2 = 1 := by omega
        have hc : c ⟨d - 1, by omega⟩ = a' := by simpa [hdpar] using hlast
        have ho : outBit = true := hout.mp hc
        simp [ho, h1, ha'_ne.symm]
      · have h1 : d % 2 = 1 := by omega
        have hc : c ⟨d - 1, by omega⟩ = a' := by simpa [hdpar] using hlast
        have ho : outBit = false := by
          cases ho' : outBit
          · rfl
          · exact absurd (hout.mpr ho') (by rw [hc]; exact ha'_ne)
        simp [ho, h1]
      · have h1 : d % 2 = 0 := by omega
        have hc : c ⟨d - 1, by omega⟩ = a := by simpa [hdpar, ha'_ne] using hlast
        have ho : outBit = true := hout.mp hc
        simp [ho, h1]
      · have h1 : (d + 1) % 2 = 0 := by omega
        have hc : c ⟨d - 1, by omega⟩ = a' := by simpa [hdpar] using hlast
        have ho : outBit = true := hout.mp hc
        simp [ho, h1, ha'_ne.symm]
      · have h1 : (d + 1) % 2 = 1 := by omega
        have hc : c ⟨d - 1, by omega⟩ = a := by simpa [hdpar, ha'_ne] using hlast
        have ho : outBit = false := by
          cases ho' : outBit
          · rfl
          · exact absurd (hout.mpr ho') (by rw [hc]; exact ha'_ne.symm)
        simp [ho, h1, ha'_ne.symm]
    · intro heq
      let c : Fin d → C := fun j =>
        if (if inBit then j.1 % 2 = 1 else j.1 % 2 = 0) then a else a'
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · intro j; rw [hLP, hPpair]; simp only [c]; split_ifs <;> simp
      · intro j hj; simp only [c]
        cases inBit <;> by_cases hp : j % 2 = 0
        · have hp1 : (j + 1) % 2 ≠ 0 := by omega
          simp [hp, hp1, ha'_ne.symm]
        · have hp1 : (j + 1) % 2 = 0 := by omega
          simp [hp, hp1, ha'_ne]
        · have hp0 : j % 2 ≠ 1 := by omega
          have hp1 : (j + 1) % 2 = 1 := by omega
          simp [hp0, hp1, ha'_ne]
        · have hp0 : j % 2 = 1 := by omega
          have hp1 : (j + 1) % 2 ≠ 1 := by omega
          simp [hp0, hp1, ha'_ne.symm]
      · cases inBit <;> simp [c, ha'_ne]
      · rw [heq]; simp only [c]
        cases inBit <;> rcases hbP' with hb | hb <;> subst b <;> by_cases hp : (d - 1) % 2 = 0
        · have h1 : d % 2 = 1 := by omega
          simp [hp, h1]
        · have h1 : d % 2 = 0 := by omega
          simp [hp, h1, ha'_ne]
        · have h1 : (d + 1) % 2 = 0 := by omega
          simp [hp, h1, ha'_ne.symm]
        · have h1 : (d + 1) % 2 = 1 := by omega
          simp [hp, h1, ha'_ne.symm]
        · have hp1 : (d - 1) % 2 ≠ 1 := by omega
          have h1 : d % 2 = 1 := by omega
          simp [hp1, h1, ha'_ne]
        · have hp1 : (d - 1) % 2 = 1 := by omega
          have h1 : d % 2 = 0 := by omega
          simp [hp1, h1]
        · have hp1 : (d - 1) % 2 ≠ 1 := by omega
          have h1 : (d + 1) % 2 = 0 := by omega
          simp [hp1, h1, ha'_ne.symm]
        · have hp1 : (d - 1) % 2 = 1 := by omega
          have h1 : (d + 1) % 2 = 1 := by omega
          simp [hp1, h1, ha'_ne.symm]

/-- Every non-rigid gap admits a common output bit reachable from BOTH inputs `false` and `true`. -/
lemma nonrigid_gap_common_out (d : ℕ) (hd : 1 ≤ d) (L : Fin d → Finset C) (a b : C)
    (hL : ∀ j, 2 ≤ (L j).card) (ha : a ∈ L ⟨0, by omega⟩)
    (hnr : ¬ IsRigidGap d L a b) :
    ∃ outBit : Bool,
      GapValidTrans d hd L a b false outBit ∧ GapValidTrans d hd L a b true outBit := by
  classical
  by_cases hd1 : d = 1
  · subst hd1
    have hab : a ≠ b := fun h => hnr (Or.inl ⟨rfl, h⟩)
    -- Show `∃ x ∈ L 0, x ≠ a ∧ x ≠ b`!
    have hex_alt : ∃ x ∈ L ⟨0, by omega⟩, x ≠ a ∧ x ≠ b := by
      by_cases hb : b ∈ L ⟨0, by omega⟩
      · have h3 : 3 ≤ (L ⟨0, by omega⟩).card := by
          by_contra hlt
          have h2 : (L ⟨0, by omega⟩).card = 2 := by have := hL ⟨0, by omega⟩; omega
          exact hnr (Or.inr ⟨L ⟨0, by omega⟩, h2, fun j => by
            have : j = ⟨0, by omega⟩ := Fin.ext (by omega); rw [this], ha, hb⟩)
        have hpos : 0 < (((L ⟨0, by omega⟩).erase a).erase b).card := by
          have h1 := Finset.pred_card_le_card_erase (s := L ⟨0, by omega⟩) (a := a)
          have h2 := Finset.pred_card_le_card_erase (s := (L ⟨0, by omega⟩).erase a) (a := b)
          omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        exact ⟨x, hx.2.2, hx.2.1, hx.1⟩
      · have hpos : 0 < ((L ⟨0, by omega⟩).erase a).card := by
          have h1 := Finset.pred_card_le_card_erase (s := L ⟨0, by omega⟩) (a := a)
          have := hL ⟨0, by omega⟩; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_erase] at hx
        exact ⟨x, hx.2, hx.1, fun heq => hb (heq ▸ hx.2)⟩
    obtain ⟨x, hxL, hxa, hxb⟩ := hex_alt
    refine ⟨false, ?_, ?_⟩
    · refine ⟨fun _ => a, fun j => by have : j = ⟨0, by omega⟩ := Fin.ext (by omega); rw [this]; exact ha,
        fun _ hj => by omega, rfl, by simp [hab]⟩
    · refine ⟨fun _ => x, fun j => by have : j = ⟨0, by omega⟩ := Fin.ext (by omega); rw [this]; exact hxL,
        fun _ hj => by omega, hxa, by simp [hxb]⟩
  · -- `d ≥ 2`:
    have hd2 : 2 ≤ d := by omega
    by_cases hL03 : 3 ≤ (L ⟨0, by omega⟩).card
    · -- `(L 0).card ≥ 3`: pick two distinct alternatives `c₁, c₂ ∈ (L 0).erase a`.
      have hcard2 : 2 ≤ ((L ⟨0, by omega⟩).erase a).card := by
        have := Finset.card_erase_of_mem ha; omega
      obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((L ⟨0, by omega⟩).erase a).card)
      rw [Finset.mem_erase] at hc₁ hc₂
      -- Some `c ∈ {c₁, c₂}` has a member `y ∈ L 1` outside `{a, c}`!
      have hcy : ∃ c ∈ L ⟨0, by omega⟩, c ≠ a ∧ ∃ y ∈ L ⟨1, by omega⟩, y ≠ a ∧ y ≠ c := by
        by_cases h1 : ∃ y ∈ L ⟨1, by omega⟩, y ≠ a ∧ y ≠ c₁
        · exact ⟨c₁, hc₁.2, hc₁.1, h1⟩
        · push Not at h1
          have hsub1 : L ⟨1, by omega⟩ ⊆ {a, c₁} := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hya : y = a
            · exact Or.inl hya
            · exact Or.inr (h1 y hy hya)
          have h2 : ∃ y ∈ L ⟨1, by omega⟩, y ≠ a ∧ y ≠ c₂ := by
            by_contra hno; push Not at hno
            have hsub2 : L ⟨1, by omega⟩ ⊆ {a} := by
              intro y hy
              have hm1 := hsub1 hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 ⊢
              rcases hm1 with hya | hyc1
              · exact hya
              · exact absurd (hno y hy (hyc1 ▸ hc₁.1)) (hyc1 ▸ hc12)
            have hle := Finset.card_le_card hsub2
            have h1 := hL ⟨1, by omega⟩; simp at hle; omega
          exact ⟨c₂, hc₂.2, hc₂.1, h2⟩
      obtain ⟨cAlt, hcAltL, hcAltNe, y, hyL, hya, hyc⟩ := hcy
      -- Walk greedily from `y` on the suffix `1, ..., d - 1` (length `d - 1 ≥ 1`)!
      let Lsuf : Fin (d - 1) → Finset C := fun j => L ⟨j.1 + 1, by omega⟩
      obtain ⟨csuf, hcsL, hcsP, hcs0⟩ := greedy_walk_from (d - 1) (by omega) Lsuf
        (fun j => hL ⟨j.1 + 1, by omega⟩) y hyL
      let outBit : Bool := decide (csuf ⟨d - 2, by omega⟩ = b)
      let mkCol : C → Fin d → C := fun first j =>
        if h : j.1 = 0 then first else csuf ⟨j.1 - 1, by omega⟩
      have hmk : ∀ first ∈ L ⟨0, by omega⟩, first ≠ y →
          (∀ j, mkCol first j ∈ L j) ∧
          (∀ j (hj : j + 1 < d), mkCol first ⟨j, by omega⟩ ≠ mkCol first ⟨j + 1, hj⟩) ∧
          mkCol first ⟨0, by omega⟩ = first ∧
          mkCol first ⟨d - 1, by omega⟩ = csuf ⟨d - 2, by omega⟩ := by
        intro first hfL hfy
        refine ⟨?_, ?_, by simp [mkCol], ?_⟩
        · intro j; simp only [mkCol]; split_ifs with hj0
          · have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [this]; exact hfL
          · have := hcsL ⟨j.1 - 1, by omega⟩
            have hfin : (⟨j.1 - 1 + 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
            simpa [Lsuf, hfin] using this
        · intro j hj
          by_cases hj0 : j = 0
          · subst hj0
            simp only [mkCol, ↓reduceDIte, show (0 + 1 ≠ 0) by omega]
            simpa [hcs0] using hfy
          · simp only [mkCol, dif_neg hj0, show (j + 1 ≠ 0) by omega, ↓reduceDIte]
            have h1 := hcsP (j - 1) (by omega)
            have hf1 : (⟨j - 1 + 1, by omega⟩ : Fin (d - 1)) = ⟨j + 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            simpa [hf1] using h1
        · simp only [mkCol, show d - 1 ≠ 0 by omega, ↓reduceDIte]
          congr 1
      obtain ⟨hL_f, hP_f, h0_f, hlast_f⟩ := hmk a ha hya.symm
      obtain ⟨hL_t, hP_t, h0_t, hlast_t⟩ := hmk cAlt hcAltL hyc.symm
      refine ⟨outBit,
        ⟨mkCol a, hL_f, hP_f, h0_f, by rw [hlast_f]; simp [outBit]⟩,
        ⟨mkCol cAlt, hL_t, hP_t, by rw [h0_t]; exact hcAltNe, by rw [hlast_t]; simp [outBit]⟩⟩
    · -- `(L 0).card = 2`: say `L 0 = {a, a'}`.
      have hL02 : (L ⟨0, by omega⟩).card = 2 := by have := hL ⟨0, by omega⟩; omega
      obtain ⟨u, v, huv, hPeq⟩ := Finset.card_eq_two.mp hL02
      have haP' : a = u ∨ a = v := by rw [hPeq] at ha; simpa using ha
      let a' : C := if a = u then v else u
      have ha'_ne : a' ≠ a := by rcases haP' with rfl | rfl <;> simp [a', huv, huv.symm]
      have hPpair : L ⟨0, by omega⟩ = {a, a'} := by
        rcases haP' with rfl | rfl
        · simp [hPeq, a']
        · rw [hPeq]; simp [a', huv.symm]; ext x; simp [or_comm]
      by_cases hallEq : ∀ j : Fin d, L j = L ⟨0, by omega⟩
      · -- All lists equal `L 0`: by non-rigidity, `b ∉ L 0`!
        have hbNot : b ∉ L ⟨0, by omega⟩ := fun hb => hnr (Or.inr ⟨L ⟨0, by omega⟩, hL02, hallEq, ha, hb⟩)
        let cf : Fin d → C := fun j => if j.1 % 2 = 0 then a else a'
        let ct : Fin d → C := fun j => if j.1 % 2 = 0 then a' else a
        refine ⟨false, ?_, ?_⟩
        · refine ⟨cf, fun j => by rw [hallEq j, hPpair]; simp only [cf]; split_ifs <;> simp,
            fun j hj => by
              simp only [cf]; by_cases hp : j % 2 = 0
              · have hp1 : (j + 1) % 2 ≠ 0 := by omega
                simp [hp, hp1, ha'_ne.symm]
              · have hp1 : (j + 1) % 2 = 0 := by omega
                simp [hp, hp1, ha'_ne],
            by simp [cf], ?_⟩
          have hmem : cf ⟨d - 1, by omega⟩ ∈ L ⟨0, by omega⟩ := by
            rw [hPpair]; simp only [cf]; split_ifs <;> simp
          have hne : cf ⟨d - 1, by omega⟩ ≠ b := fun h => hbNot (h ▸ hmem)
          simp [hne]
        · refine ⟨ct, fun j => by rw [hallEq j, hPpair]; simp only [ct]; split_ifs <;> simp,
            fun j hj => by
              simp only [ct]; by_cases hp : j % 2 = 0
              · have hp1 : (j + 1) % 2 ≠ 0 := by omega
                simp [hp, hp1, ha'_ne]
              · have hp1 : (j + 1) % 2 = 0 := by omega
                simp [hp, hp1, ha'_ne.symm],
            by simp [ct, ha'_ne], ?_⟩
          have hmem : ct ⟨d - 1, by omega⟩ ∈ L ⟨0, by omega⟩ := by
            rw [hPpair]; simp only [ct]; split_ifs <;> simp
          have hne : ct ⟨d - 1, by omega⟩ ≠ b := fun h => hbNot (h ▸ hmem)
          simp [hne]
      · -- Some `j ≥ 1` has `L j ≠ L 0`; take the smallest such `m`!
        push Not at hallEq
        have hex_m : ∃ m : ℕ, ∃ hm : m < d, L ⟨m, hm⟩ ≠ L ⟨0, by omega⟩ := by
          obtain ⟨j, hj⟩ := hallEq; exact ⟨j.1, j.2, hj⟩
        let m := Nat.find hex_m
        obtain ⟨hm_lt, hm_ne⟩ := Nat.find_spec hex_m
        have hm_pos : 1 ≤ m := by
          by_contra h0
          have hm0 : Nat.find hex_m = 0 := by omega
          exact hm_ne (by congr 1; exact Fin.ext hm0)
        have hprev_eq : ∀ j : ℕ, (hj : j < m) → L ⟨j, by omega⟩ = L ⟨0, by omega⟩ := by
          intro j hj; by_contra hne
          have := Nat.find_min' hex_m ⟨by omega, hne⟩; omega
        -- Pick `y ∈ L m \ L 0`!
        have hy_ex : (L ⟨m, hm_lt⟩ \ L ⟨0, by omega⟩).Nonempty := by
          by_contra hmt
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hmt
          exact hm_ne (Finset.eq_of_subset_of_card_le hmt (by rw [hL02]; exact hL ⟨m, hm_lt⟩))
        obtain ⟨y, hy⟩ := hy_ex
        rw [Finset.mem_sdiff] at hy
        -- Walk greedily from `y` on `m, m + 1, ..., d - 1` (length `d - m ≥ 1`)!
        let Lsuf : Fin (d - m) → Finset C := fun j => L ⟨j.1 + m, by omega⟩
        obtain ⟨csuf, hcsL, hcsP, hcs0⟩ := greedy_walk_from (d - m) (by omega) Lsuf
          (fun j => hL ⟨j.1 + m, by omega⟩) y (by simpa [Lsuf] using hy.1)
        let outBit : Bool := decide (csuf ⟨d - m - 1, by omega⟩ = b)
        let mkCol : Bool → Fin d → C := fun startAlt j =>
          if h : j.1 < m then
            if (if startAlt then j.1 % 2 = 1 else j.1 % 2 = 0) then a else a'
          else csuf ⟨j.1 - m, by omega⟩
        have hmk : ∀ startAlt : Bool,
            (∀ j, mkCol startAlt j ∈ L j) ∧
            (∀ j (hj : j + 1 < d), mkCol startAlt ⟨j, by omega⟩ ≠ mkCol startAlt ⟨j + 1, hj⟩) ∧
            (if startAlt then mkCol startAlt ⟨0, by omega⟩ ≠ a else mkCol startAlt ⟨0, by omega⟩ = a) ∧
            mkCol startAlt ⟨d - 1, by omega⟩ = csuf ⟨d - m - 1, by omega⟩ := by
          intro startAlt
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro j; simp only [mkCol]
            by_cases hjm : j.1 < m
            · simp only [hjm, ↓reduceDIte]
              rw [hprev_eq j.1 hjm, hPpair]; split_ifs <;> simp
            · simp only [hjm, ↓reduceDIte]
              have := hcsL ⟨j.1 - m, by omega⟩
              have hfin : (⟨j.1 - m + m, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
              simpa [Lsuf, hfin] using this
          · intro j hj
            by_cases h1 : j + 1 < m
            · have h0 : j < m := by omega
              simp only [mkCol, h0, h1, ↓reduceDIte]
              cases startAlt
              · simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hp : j % 2 = 0
                · have hp1 : (j + 1) % 2 ≠ 0 := by omega
                  simp [hp, hp1, ha'_ne.symm]
                · have hp1 : (j + 1) % 2 = 0 := by omega
                  simp [hp, hp1, ha'_ne]
              · simp only [↓reduceIte]
                by_cases hp : j % 2 = 1
                · have hp1 : (j + 1) % 2 ≠ 1 := by omega
                  simp [hp, hp1, ha'_ne.symm]
                · have hp1 : (j + 1) % 2 = 1 := by omega
                  simp [hp, hp1, ha'_ne]
            · by_cases h0 : j < m
              · have hjm : j + 1 = m := by omega
                simp only [mkCol, h0, h1, ↓reduceDIte]
                have hzero : (⟨j + 1 - m, by omega⟩ : Fin (d - m)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hzero, hcs0]
                intro heq
                apply hy.2
                rw [← heq, hPpair]; split_ifs <;> simp
              · simp only [mkCol, h0, h1, ↓reduceDIte]
                have hstep := hcsP (j - m) (by omega)
                have hf1 : (⟨j - m + 1, by omega⟩ : Fin (d - m)) = ⟨j + 1 - m, by omega⟩ := Fin.ext (by dsimp; omega)
                simpa [hf1] using hstep
          · cases startAlt <;> simp [mkCol, show 0 < m by omega, ha'_ne]
          · simp only [mkCol, show ¬ (d - 1 < m) by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
        obtain ⟨hLf, hPf, h0f, hlf⟩ := hmk false
        obtain ⟨hLt, hPt, h0t, hlt⟩ := hmk true
        refine ⟨outBit,
          ⟨mkCol false, hLf, hPf, h0f, by rw [hlf]; simp [outBit]⟩,
          ⟨mkCol true, hLt, hPt, h0t, by rw [hlt]; simp [outBit]⟩⟩

end GapCalculus

end LocalListEdgeColouring
