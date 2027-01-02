-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalListEdgeColouring.PartI_Distinct

import Mathlib.Tactic

@[expose] public section

namespace LocalListEdgeColouring

/-!
# Part I (Section 4): A Matching Covering Vertices of Degree Three, and
Distinct Incident 3-Lists on Bridgeless Cubic Multigraphs

Proves:
- `extend_distinct_pairs` (extending any centre matching colour to distinct 2-element arm lists)
- `color_star_digraph` (colouring an outdegree-≤ 1 star digraph with optional shared-edge sink pairs)
- `theorem_4_1_directions` (Theorem `n:directions`)
- `theorem_3_1_distinct_bridgeless_cubic` (Theorem `n:distinct`, Case 2, with Petersen as typed hypothesis)
-/

section StarDigraph

variable {C : Type*} [DecidableEq C]

/-- Any prescribed colour `c₀` on the matching edge of a star extends to distinct colours
in two distinct 2-element arm lists `A₁ ≠ A₂`. -/
lemma extend_distinct_pairs {A₁ A₂ : Finset C} (h₁ : A₁.card = 2) (h₂ : A₂.card = 2)
    (hne : A₁ ≠ A₂) (c₀ : C) :
    ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂, a₁ ≠ c₀ ∧ a₂ ≠ c₀ ∧ a₁ ≠ a₂ := by
  have h1pos : 1 ≤ (A₁.erase c₀).card := by
    have := Finset.pred_card_le_card_erase (s := A₁) (a := c₀); omega
  have h2pos : 1 ≤ (A₂.erase c₀).card := by
    have := Finset.pred_card_le_card_erase (s := A₂) (a := c₀); omega
  -- If `A₁.erase c₀` and `A₂.erase c₀` were equal singletons `{x}`, then `c₀ ∈ A₁` and `c₀ ∈ A₂`,
  -- so `A₁ = {c₀, x} = A₂`, contradiction!
  by_cases hgt1 : 2 ≤ (A₁.erase c₀).card
  · obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp (by omega : 0 < (A₂.erase c₀).card)
    have hcard : 0 < ((A₁.erase c₀).erase a₂).card := by
      have := Finset.pred_card_le_card_erase (s := A₁.erase c₀) (a := a₂); omega
    obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp hcard
    rw [Finset.mem_erase, Finset.mem_erase] at ha₁
    rw [Finset.mem_erase] at ha₂
    exact ⟨a₁, ha₁.2.2, a₂, ha₂.2, ha₁.2.1, ha₂.1, ha₁.1⟩
  · by_cases hgt2 : 2 ≤ (A₂.erase c₀).card
    · obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < (A₁.erase c₀).card)
      have hcard : 0 < ((A₂.erase c₀).erase a₁).card := by
        have := Finset.pred_card_le_card_erase (s := A₂.erase c₀) (a := a₁); omega
      obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp hcard
      rw [Finset.mem_erase] at ha₁
      rw [Finset.mem_erase, Finset.mem_erase] at ha₂
      exact ⟨a₁, ha₁.2, a₂, ha₂.2.2, ha₁.1, ha₂.2.1, ha₂.1.symm⟩
    · have h1eq : (A₁.erase c₀).card = 1 := by omega
      have h2eq : (A₂.erase c₀).card = 1 := by omega
      have hc01 : c₀ ∈ A₁ := by
        by_contra h; rw [Finset.erase_eq_of_notMem h] at h1eq; omega
      have hc02 : c₀ ∈ A₂ := by
        by_contra h; rw [Finset.erase_eq_of_notMem h] at h2eq; omega
      obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp h1eq
      obtain ⟨a₂, ha₂⟩ := Finset.card_eq_one.mp h2eq
      have ha₁m : a₁ ∈ A₁.erase c₀ := by rw [ha₁]; simp
      have ha₂m : a₂ ∈ A₂.erase c₀ := by rw [ha₂]; simp
      rw [Finset.mem_erase] at ha₁m ha₂m
      have ha12 : a₁ ≠ a₂ := by
        intro heq; subst heq
        apply hne
        rw [← Finset.insert_erase hc01, ← Finset.insert_erase hc02, ha₁, ha₂]
      exact ⟨a₁, ha₁m.2, a₂, ha₂m.2, ha₁m.1, ha₂m.1, ha12⟩

/-- Helper: trimming two distinct sets of size ≥ 2 into two distinct 2-element subsets. -/
lemma trim_distinct_pairs {S₁ S₂ : Finset C} (h₁ : 2 ≤ S₁.card) (h₂ : 2 ≤ S₂.card)
    (hne : S₁ ≠ S₂) :
    ∃ A₁ A₂ : Finset C, A₁ ⊆ S₁ ∧ A₂ ⊆ S₂ ∧ A₁.card = 2 ∧ A₂.card = 2 ∧ A₁ ≠ A₂ := by
  have hdiff : (S₁ \ S₂).Nonempty ∨ (S₂ \ S₁).Nonempty := by
    by_contra h
    push Not at h
    rw [Finset.sdiff_eq_empty_iff_subset, Finset.sdiff_eq_empty_iff_subset] at h
    exact hne (Finset.Subset.antisymm h.1 h.2)
  rcases hdiff with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [Finset.mem_sdiff] at hx
    have hrem : 1 ≤ (S₁.erase x).card := by
      have := Finset.card_erase_of_mem hx.1; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (S₁.erase x).card)
    rw [Finset.mem_erase] at hy
    obtain ⟨A₂, hA₂sub, hA₂card⟩ := Finset.exists_subset_card_eq h₂
    refine ⟨{x, y}, A₂, ?_, hA₂sub, Finset.card_pair hy.1.symm, hA₂card, ?_⟩
    · intro z hz; simp at hz; rcases hz with rfl | rfl; exact hx.1; exact hy.2
    · intro heq; exact hx.2 (hA₂sub (heq ▸ Finset.mem_insert_self x {y}))
  · rw [Finset.mem_sdiff] at hx
    have hrem : 1 ≤ (S₂.erase x).card := by
      have := Finset.card_erase_of_mem hx.1; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (S₂.erase x).card)
    rw [Finset.mem_erase] at hy
    obtain ⟨A₁, hA₁sub, hA₁card⟩ := Finset.exists_subset_card_eq h₁
    refine ⟨A₁, {x, y}, hA₁sub, ?_, hA₁card, Finset.card_pair hy.1.symm, ?_⟩
    · intro z hz; simp at hz; rcases hz with rfl | rfl; exact hx.1; exact hy.2
    · intro heq; exact hx.2 (hA₁sub (heq.symm ▸ Finset.mem_insert_self x {y}))

/-- Functional outdegree-≤ 1 star digraph colouring (handles sinks, shared-matching-edge
sink pairs, directed cycles, and trees leading into sinks or cycles). -/
lemma color_star_digraph {ι : Type*} [DecidableEq ι]
    (S : Finset ι)
    (arm : ι → Bool → Finset C)
    (harm_card : ∀ x ∈ S, ∀ b, (arm x b).card = 2)
    (harm_ne : ∀ x ∈ S, arm x false ≠ arm x true)
    (mList : ι → Finset C)
    (next : ι → Option (ι × Bool))
    (hnext_ne : ∀ x ∈ S, ∀ y b, next x = some (y, b) → y ∈ S ∧ y ≠ x)
    (hmList : ∀ x ∈ S, (if (next x).isSome then 3 else 1) ≤ (mList x).card)
    (pair : ι → Option ι)
    (hpair_symm : ∀ x ∈ S, ∀ y, pair x = some y →
      y ∈ S ∧ y ≠ x ∧ pair y = some x ∧ next x = none ∧ next y = none ∧ mList x = mList y)
    [Nonempty C] :
    ∃ (cm : ι → C) (ca : ι → Bool → C),
      (∀ x ∈ S, cm x ∈ mList x) ∧
      (∀ x ∈ S, ∀ b, ca x b ∈ arm x b) ∧
      (∀ x ∈ S, ca x false ≠ ca x true ∧ ca x false ≠ cm x ∧ ca x true ≠ cm x) ∧
      (∀ x ∈ S, ∀ y b, next x = some (y, b) → cm x ≠ ca y b) ∧
      (∀ x ∈ S, ∀ y, pair x = some y → cm x = cm y) := by
  classical
  -- Strong induction on `S.card`.
  suffices hmain : ∀ n, ∀ (S : Finset ι) (mList : ι → Finset C) (next : ι → Option (ι × Bool)) (pair : ι → Option ι),
      S.card ≤ n →
      (∀ x ∈ S, ∀ b, (arm x b).card = 2) →
      (∀ x ∈ S, arm x false ≠ arm x true) →
      (∀ x ∈ S, ∀ y b, next x = some (y, b) → y ∈ S ∧ y ≠ x) →
      (∀ x ∈ S, (if (next x).isSome then 3 else 1) ≤ (mList x).card) →
      (∀ x ∈ S, ∀ y, pair x = some y →
        y ∈ S ∧ y ≠ x ∧ pair y = some x ∧ next x = none ∧ next y = none ∧ mList x = mList y) →
      ∃ (cm : ι → C) (ca : ι → Bool → C),
        (∀ x ∈ S, cm x ∈ mList x) ∧
        (∀ x ∈ S, ∀ b, ca x b ∈ arm x b) ∧
        (∀ x ∈ S, ca x false ≠ ca x true ∧ ca x false ≠ cm x ∧ ca x true ≠ cm x) ∧
        (∀ x ∈ S, ∀ y b, next x = some (y, b) → cm x ≠ ca y b) ∧
        (∀ x ∈ S, ∀ y, pair x = some y → cm x = cm y) by
    exact hmain S.card S mList next pair (le_refl _) harm_card harm_ne hnext_ne hmList hpair_symm
  intro n
  induction n with
  | zero =>
      intro S _ _ _ hcard _ _ _ _ _
      have hmt : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hmt
      exact ⟨fun _ => Classical.arbitrary C, fun _ _ => Classical.arbitrary C,
        fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h,
        fun _ h => by simp at h, fun _ h => by simp at h⟩
  | succ k ih =>
      intro S mList next pair hcard harm_c harm_n hnext hmL hpair
      by_cases hmt : S = ∅
      · subst hmt
        exact ⟨fun _ => Classical.arbitrary C, fun _ _ => Classical.arbitrary C,
          fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h,
          fun _ h => by simp at h, fun _ h => by simp at h⟩
      · -- Helper: given a nonempty subset `R ⊆ S` with a valid colouring `(cmR, caR)` on `R`
        -- (respecting `next` inside `R` and `pair` closed under `R`, and no edge from `R` to `S \ R`),
        -- reduce to `S' = S \ R` via IH!
        have hpeel : ∀ (R : Finset ι), R ⊆ S → R.Nonempty →
            (∀ x ∈ R, ∀ y b, next x = some (y, b) → y ∈ R) →
            (∀ x ∈ R, ∀ y, pair x = some y → y ∈ R) →
            ∀ (cmR : ι → C) (caR : ι → Bool → C),
              (∀ x ∈ R, cmR x ∈ mList x) →
              (∀ x ∈ R, ∀ b, caR x b ∈ arm x b) →
              (∀ x ∈ R, caR x false ≠ caR x true ∧ caR x false ≠ cmR x ∧ caR x true ≠ cmR x) →
              (∀ x ∈ R, ∀ y b, next x = some (y, b) → cmR x ≠ caR y b) →
              (∀ x ∈ R, ∀ y, pair x = some y → cmR x = cmR y) →
              ∃ (cm : ι → C) (ca : ι → Bool → C),
                (∀ x ∈ S, cm x ∈ mList x) ∧
                (∀ x ∈ S, ∀ b, ca x b ∈ arm x b) ∧
                (∀ x ∈ S, ca x false ≠ ca x true ∧ ca x false ≠ cm x ∧ ca x true ≠ cm x) ∧
                (∀ x ∈ S, ∀ y b, next x = some (y, b) → cm x ≠ ca y b) ∧
                (∀ x ∈ S, ∀ y, pair x = some y → cm x = cm y) := by
          intro R hRsub hRne hRnext hRpair cmR caR hRm hRa hRloc hRarrow hRpeq
          let S' := S \ R
          have hS'card : S'.card ≤ k := by
            have hlt : S'.card < S.card := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
              obtain ⟨r₀, hr₀⟩ := hRne
              exact ⟨r₀, hRsub hr₀, by simp [S', hr₀]⟩
            omega
          let next' : ι → Option (ι × Bool) := fun x =>
            match next x with
            | none => none
            | some (y, b) => if y ∈ R then none else some (y, b)
          let mList' : ι → Finset C := fun x =>
            match next x with
            | none => mList x
            | some (y, b) => if y ∈ R then (mList x).erase (caR y b) else mList x
          let pair' : ι → Option ι := fun x =>
            if x ∈ S' then pair x else none
          have hS'ih := ih S' mList' next' pair' hS'card
            (fun x hx => harm_c x (Finset.sdiff_subset hx))
            (fun x hx => harm_n x (Finset.sdiff_subset hx))
            (by
              intro x hx y b hnx
              simp only [next'] at hnx
              cases h : next x with
              | none => simp [h] at hnx
              | some yb =>
                  rcases yb with ⟨y', b'⟩
                  simp only [h] at hnx
                  by_cases hyR : y' ∈ R
                  · simp [hyR] at hnx
                  · simp only [hyR, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hnx
                    rcases hnx with ⟨rfl, rfl⟩
                    have := hnext x (Finset.sdiff_subset hx) y' b' h
                    exact ⟨Finset.mem_sdiff.mpr ⟨this.1, hyR⟩, this.2⟩)
            (by
              intro x hx
              have hxS := Finset.sdiff_subset hx
              have horig := hmL x hxS
              cases h : next x with
              | none => simpa [next', mList', h] using horig
              | some yb =>
                  rcases yb with ⟨y, b⟩
                  simp only [h, Option.isSome_some, ↓reduceIte] at horig
                  simp only [next', mList', h]
                  by_cases hyR : y ∈ R
                  · simp only [hyR, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
                    have := Finset.pred_card_le_card_erase (s := mList x) (a := caR y b)
                    omega
                  · simp only [hyR, ↓reduceIte, Option.isSome_some]; exact horig)
            (by
              intro x hx y hpx
              simp only [pair', hx, ↓reduceIte] at hpx
              have hp := hpair x (Finset.sdiff_subset hx) y hpx
              have hyNotR : y ∉ R := fun hyR =>
                (Finset.mem_sdiff.mp hx).2 (hRpair y hyR x hp.2.2.1)
              have hyS' : y ∈ S' := Finset.mem_sdiff.mpr ⟨hp.1, hyNotR⟩
              refine ⟨hyS', hp.2.1, by simp [pair', hyS', hp.2.2.1],
                by simp [next', hp.2.2.2.1], by simp [next', hp.2.2.2.2.1],
                by simp [mList', hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]⟩)
          obtain ⟨cm', ca', hcm', hca', hloc', harrow', hpeq'⟩ := hS'ih
          refine ⟨fun x => if x ∈ R then cmR x else cm' x,
                  fun x b => if x ∈ R then caR x b else ca' x b, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            by_cases hxR : x ∈ R
            · simp only [if_pos hxR]; exact hRm x hxR
            · simp only [if_neg hxR]
              have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hx, hxR⟩
              have hmem := hcm' x hxS'
              simp only [mList'] at hmem
              cases h : next x with
              | none => simpa [h] using hmem
              | some yb =>
                  rcases yb with ⟨y, b⟩
                  simp only [h] at hmem
                  split_ifs at hmem
                  · exact Finset.erase_subset _ _ hmem
                  · exact hmem
          · intro x hx b
            by_cases hxR : x ∈ R
            · simp only [if_pos hxR]; exact hRa x hxR b
            · simp only [if_neg hxR]; exact hca' x (Finset.mem_sdiff.mpr ⟨hx, hxR⟩) b
          · intro x hx
            by_cases hxR : x ∈ R
            · simp only [if_pos hxR]; exact hRloc x hxR
            · simp only [if_neg hxR]; exact hloc' x (Finset.mem_sdiff.mpr ⟨hx, hxR⟩)
          · intro x hx y b hnx
            by_cases hxR : x ∈ R
            · have hyR := hRnext x hxR y b hnx
              simp only [if_pos hxR, if_pos hyR]
              exact hRarrow x hxR y b hnx
            · have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hx, hxR⟩
              by_cases hyR : y ∈ R
              · simp only [if_neg hxR, if_pos hyR]
                have hmem := hcm' x hxS'
                simp only [mList', hnx, hyR, ↓reduceIte] at hmem
                exact (Finset.mem_erase.mp hmem).1
              · simp only [if_neg hxR, if_neg hyR]
                exact harrow' x hxS' y b (by simp [next', hnx, hyR])
          · intro x hx y hpx
            by_cases hxR : x ∈ R
            · have hyR := hRpair x hxR y hpx
              simp only [if_pos hxR, if_pos hyR]; exact hRpeq x hxR y hpx
            · have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hx, hxR⟩
              have hp := hpair x hx y hpx
              have hyNotR : y ∉ R := fun hyR => hxR (hRpair y hyR x hp.2.2.1)
              simp only [if_neg hxR, if_neg hyNotR]
              exact hpeq' x hxS' y (by simp [pair', hxS', hpx])
        -- Now case split: is there a sink `x ∈ S` (`next x = none`)?
        by_cases hsink : ∃ x ∈ S, next x = none
        · obtain ⟨x, hxS, hnx⟩ := hsink
          have hxm_pos : 0 < (mList x).card := by
            have := hmL x hxS
            simp only [hnx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at this
            omega
          obtain ⟨cx, hcx⟩ := Finset.card_pos.mp hxm_pos
          obtain ⟨a1x, ha1x, a2x, ha2x, h1x, h2x, h12x⟩ :=
            extend_distinct_pairs (harm_c x hxS false) (harm_c x hxS true) (harm_n x hxS) cx
          cases hpx : pair x with
          | none =>
              refine hpeel {x} (Finset.singleton_subset_iff.mpr hxS) (Finset.singleton_nonempty x)
                (fun z hz y b hnz => by simp at hz; subst hz; simp [hnx] at hnz)
                (fun z hz y hpz => by simp at hz; subst hz; simp [hpx] at hpz)
                (fun _ => cx) (fun _ b => if b then a2x else a1x)
                (fun z hz => by simp at hz; subst hz; exact hcx)
                (fun z hz b => by simp at hz; subst hz; cases b <;> simp [ha1x, ha2x])
                (fun z hz => by simp at hz; subst hz; exact ⟨h12x, h1x, h2x⟩)
                (fun z hz y b hnz => by simp at hz; subst hz; simp [hnx] at hnz)
                (fun z hz y hpz => by simp at hz; subst hz; simp [hpx] at hpz)
          | some y =>
              have hp := hpair x hxS y hpx
              obtain ⟨a1y, ha1y, a2y, ha2y, h1y, h2y, h12y⟩ :=
                extend_distinct_pairs (harm_c y hp.1 false) (harm_c y hp.1 true) (harm_n y hp.1) cx
              refine hpeel {x, y}
                (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact hxS; exact hp.1)
                ⟨x, Finset.mem_insert_self _ _⟩
                (fun z hz w b hnz => by
                  simp at hz; rcases hz with rfl | rfl
                  · simp [hnx] at hnz
                  · simp [hp.2.2.2.2.1] at hnz)
                (fun z hz w hpz => by
                  simp at hz; rcases hz with rfl | rfl
                  · rw [hpx] at hpz; injection hpz with h; subst h; simp
                  · rw [hp.2.2.1] at hpz; injection hpz with h; subst h; simp)
                (fun _ => cx)
                (fun z b => if z = x then (if b then a2x else a1x) else (if b then a2y else a1y))
                (fun z hz => by
                  simp at hz; rcases hz with rfl | rfl
                  · exact hcx
                  · rw [← hp.2.2.2.2.2]; exact hcx)
                (fun z hz b => by
                  simp at hz; rcases hz with rfl | rfl
                  · cases b <;> simp [ha1x, ha2x]
                  · cases b <;> simp [hp.2.1, ha1y, ha2y])
                (fun z hz => by
                  simp at hz; rcases hz with rfl | rfl
                  · simp [h12x, h1x, h2x]
                  · simp [hp.2.1, h12y, h1y, h2y])
                (fun z hz w b hnz => by
                  simp at hz; rcases hz with rfl | rfl
                  · simp [hnx] at hnz
                  · simp [hp.2.2.2.2.1] at hnz)
                (fun _ _ _ _ => rfl)
        · -- Every `x ∈ S` has `next x = some (y, b)` with `y ∈ S` and `y ≠ x`, and `pair x = none`!
          push Not at hsink
          have hsome : ∀ x ∈ S, ∃ y b, next x = some (y, b) ∧ y ∈ S ∧ y ≠ x := by
            intro x hx
            cases h : next x with
            | none => exact absurd h (hsink x hx)
            | some yb =>
                rcases yb with ⟨y, b⟩
                exact ⟨y, b, rfl, hnext x hx y b h⟩
          have hpair_none : ∀ x ∈ S, pair x = none := by
            intro x hx
            cases h : pair x with
            | none => rfl
            | some y => exact absurd (hpair x hx y h).2.2.2.1 (hsink x hx)
          -- Extract a directed cycle `cyc : List ι` in `S` by following `next` for `S.card + 1` steps!
          obtain ⟨x₀, hx₀⟩ := Finset.ne_empty_iff_nonempty.mp hmt
          let step : ι → ι := fun x =>
            if h : x ∈ S then Classical.choose (hsome x h) else x
          have hstep_mem : ∀ x ∈ S, step x ∈ S := fun x hx => by
            simp only [step, dif_pos hx]
            exact (Classical.choose_spec (Classical.choose_spec (hsome x hx))).2.1
          have hstep_next : ∀ x ∈ S, ∃ b, next x = some (step x, b) := fun x hx => by
            simp only [step, dif_pos hx]
            exact ⟨Classical.choose (Classical.choose_spec (hsome x hx)),
                   (Classical.choose_spec (Classical.choose_spec (hsome x hx))).1⟩
          -- Iterates `f t = step^[t] x₀` lie in `S`; by pigeonhole on `Fin (S.card + 1)`, two agree!
          have hf_mem : ∀ t, step^[t] x₀ ∈ S := by
            intro t; induction t with
            | zero => exact hx₀
            | succ m ihm => rw [Function.iterate_succ_apply']; exact hstep_mem _ ihm
          have hrep : ∃ p q, p < q ∧ q ≤ S.card ∧ step^[p] x₀ = step^[q] x₀ := by
            have hnotinj : ¬ Function.Injective (fun t : Fin (S.card + 1) => (⟨step^[t.1] x₀, hf_mem t.1⟩ : S)) := by
              intro hinj
              have hle := Fintype.card_le_of_injective _ hinj
              simp at hle
            rw [Function.Injective] at hnotinj
            push Not at hnotinj
            obtain ⟨t₁, t₂, heq, hne⟩ := hnotinj
            have hval : step^[t₁.1] x₀ = step^[t₂.1] x₀ := congrArg Subtype.val heq
            rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · exact ⟨t₁.1, t₂.1, hlt, by omega, hval⟩
            · exact ⟨t₂.1, t₁.1, hgt, by omega, hval.symm⟩
          -- Take the shortest cycle: minimize `len = q - p ≥ 1` (actually `≥ 2` since `step x ≠ x`).
          have hcyc_ex : ∃ (z : ι) (m : ℕ), z ∈ S ∧ 2 ≤ m ∧
              step^[m] z = z ∧ ∀ i j, i < m → j < m → step^[i] z = step^[j] z → i = j := by
            -- Minimize `m ≥ 1` such that `∃ z ∈ S, step^[m] z = z`.
            have hex1 : ∃ m, 1 ≤ m ∧ ∃ z ∈ S, step^[m] z = z := by
              obtain ⟨p, q, hpq, _, heq⟩ := hrep
              refine ⟨q - p, by omega, step^[p] x₀, hf_mem p, ?_⟩
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : p ≤ q)]
              exact heq.symm
            let m := Nat.find hex1
            have hm := Nat.find_spec hex1
            obtain ⟨z, hzS, hzm⟩ := hm.2
            have hm2 : 2 ≤ m := by
              by_contra hlt
              have hm1 : Nat.find hex1 = 1 := by omega
              rw [hm1, Function.iterate_one] at hzm
              obtain ⟨b, hb⟩ := hstep_next z hzS
              exact (hnext z hzS _ b hb).2 hzm
            have hstep_z : ∀ t, step^[t] z ∈ S := by
              intro t; induction t with
              | zero => exact hzS
              | succ t iht => rw [Function.iterate_succ_apply']; exact hstep_mem _ iht
            refine ⟨z, m, hzS, hm2, hzm, ?_⟩
            intro i j hi hj heq
            by_contra hne
            wlog hlt : i < j generalizing i j
            · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
            have hsmaller : 1 ≤ j - i ∧ ∃ w ∈ S, step^[j - i] w = w := by
              refine ⟨by omega, step^[i] z, hstep_z i, ?_⟩
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ j)]
              exact heq.symm
            have hle := Nat.find_min' hex1 hsmaller
            omega
          obtain ⟨z, m, hzS, hm2, hzm, hzinj⟩ := hcyc_ex
          let cyc : Fin m → ι := fun i => step^[i.1] z
          have hstep_z : ∀ t, step^[t] z ∈ S := by
            intro t; induction t with
            | zero => exact hzS
            | succ t iht => rw [Function.iterate_succ_apply']; exact hstep_mem _ iht
          have hcyc_mem : ∀ i : Fin m, cyc i ∈ S := fun i => hstep_z i.1
          have hcyc_inj : Function.Injective cyc := fun i j hij => Fin.ext (hzinj i.1 j.1 i.2 j.2 hij)
          have hcyc_step : ∀ i : Fin m, step (cyc i) = cyc (cycNext hm2 i) := by
            intro i
            simp only [cyc, cycNext]
            rw [← Function.iterate_succ_apply' step i.1 z]
            by_cases hlast : i.1 + 1 = m
            · rw [hlast, Nat.mod_self, Function.iterate_zero_apply]
              rw [show i.1.succ = m by omega]; exact hzm
            · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m)]
          have hcyc_next : ∀ i : Fin m, ∃ b, next (cyc i) = some (cyc (cycNext hm2 i), b) := by
            intro i
            obtain ⟨b, hb⟩ := hstep_next (cyc i) (hcyc_mem i)
            rw [hcyc_step i] at hb
            exact ⟨b, hb⟩
          let nextB : Fin m → Bool := fun i => Classical.choose (hcyc_next i)
          have hnextB : ∀ i : Fin m, next (cyc i) = some (cyc (cycNext hm2 i), nextB i) :=
            fun i => Classical.choose_spec (hcyc_next i)
          -- Colour the cycle `cyc 0, cyc 1, ..., cyc (m-1)`:
          -- Step A: pick `cm0 ∈ mList (cyc 0) \ arm (cyc 1) (nextB 0)`!
          let i0 : Fin m := ⟨0, by omega⟩
          let i1 : Fin m := cycNext hm2 i0
          have hcm0_pos : 0 < (mList (cyc i0) \ arm (cyc i1) (nextB i0)).card := by
            have h1 := hmL (cyc i0) (hcyc_mem i0)
            rw [hnextB i0] at h1; simp only [Option.isSome_some, ↓reduceIte] at h1
            have h2 := harm_c (cyc i1) (hcyc_mem i1) (nextB i0)
            have h3 := Finset.card_sdiff_add_card_inter (mList (cyc i0)) (arm (cyc i1) (nextB i0))
            have h4 : (mList (cyc i0) ∩ arm (cyc i1) (nextB i0)).card ≤ (arm (cyc i1) (nextB i0)).card :=
              Finset.card_le_card Finset.inter_subset_right
            omega
          obtain ⟨cm0, hcm0⟩ := Finset.card_pos.mp hcm0_pos
          rw [Finset.mem_sdiff] at hcm0
          obtain ⟨a0f, ha0f, a0t, ha0t, h0f, h0t, h0ft⟩ :=
            extend_distinct_pairs (harm_c (cyc i0) (hcyc_mem i0) false)
              (harm_c (cyc i0) (hcyc_mem i0) true) (harm_n (cyc i0) (hcyc_mem i0)) cm0
          -- Step B: colour backwards `t = 0, 1, ..., m - 1`, where `t = 0` is `i0`,
          -- `t = 1` is `cyc (m - 1)`, ..., `t = m - 1` is `cyc 1`!
          -- Specifically, define `backIdx t = (m - t) % m`. Then `cycNext (backIdx (t+1)) = backIdx t`!
          have hback_ex : ∀ t : ℕ, t < m →
              ∃ (cmC : ℕ → C) (caC : ℕ → Bool → C),
                cmC 0 = cm0 ∧
                (∀ b, caC 0 b = if b then a0t else a0f) ∧
                (∀ j, j ≤ t →
                  let idx : Fin m := ⟨(m - j) % m, Nat.mod_lt _ (by omega)⟩
                  cmC j ∈ mList (cyc idx) ∧
                  (∀ b, caC j b ∈ arm (cyc idx) b) ∧
                  caC j false ≠ caC j true ∧
                  caC j false ≠ cmC j ∧
                  caC j true ≠ cmC j) ∧
                (∀ j, j + 1 ≤ t →
                  let idx : Fin m := ⟨(m - (j + 1)) % m, Nat.mod_lt _ (by omega)⟩
                  cmC (j + 1) ≠ caC j (nextB idx)) := by
            intro t
            induction t with
            | zero =>
                intro _
                refine ⟨fun _ => cm0, fun _ b => if b then a0t else a0f, rfl, fun _ => rfl, ?_, fun _ hj => by omega⟩
                intro j hj
                have hj0 : j = 0 := by omega
                subst hj0
                have hidx : (⟨(m - 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i0 := by
                  ext; simp [i0]
                simp only [hidx]
                exact ⟨hcm0.1, fun b => by cases b <;> simp [ha0f, ha0t], h0ft, h0f, h0t⟩
            | succ r ihr =>
                intro hr
                obtain ⟨cmP, caP, hP0m, hP0a, hPloc, hParrow⟩ := ihr (by omega)
                let idx : Fin m := ⟨(m - (r + 1)) % m, Nat.mod_lt _ (by omega)⟩
                have hml3 : 3 ≤ (mList (cyc idx)).card := by
                  have := hmL (cyc idx) (hcyc_mem idx)
                  rw [hnextB idx] at this; simpa using this
                let forbid : C := caP r (nextB idx)
                have hpick_pos : 0 < ((mList (cyc idx)).erase forbid).card := by
                  have := Finset.pred_card_le_card_erase (s := mList (cyc idx)) (a := forbid)
                  omega
                obtain ⟨cmNew, hcmNew⟩ := Finset.card_pos.mp hpick_pos
                rw [Finset.mem_erase] at hcmNew
                obtain ⟨afNew, hafNew, atNew, hatNew, hfn, htn, hftn⟩ :=
                  extend_distinct_pairs (harm_c (cyc idx) (hcyc_mem idx) false)
                    (harm_c (cyc idx) (hcyc_mem idx) true) (harm_n (cyc idx) (hcyc_mem idx)) cmNew
                let cmC : ℕ → C := fun j => if j ≤ r then cmP j else cmNew
                let caC : ℕ → Bool → C := fun j b => if j ≤ r then caP j b else (if b then atNew else afNew)
                refine ⟨cmC, caC, ?_, ?_, ?_, ?_⟩
                · simp [cmC, hP0m]
                · intro b; simp [caC, hP0a]
                · intro j hj
                  by_cases hle : j ≤ r
                  · simp only [cmC, caC, hle, ↓reduceIte]; exact hPloc j hle
                  · have hjeq : j = r + 1 := by omega
                    rw [hjeq]
                    simp only [cmC, caC, show ¬ (r + 1 ≤ r) by omega, ↓reduceIte]
                    refine ⟨hcmNew.2, fun b => ?_, hftn, hfn, htn⟩
                    cases b
                    · exact hafNew
                    · exact hatNew
                · intro j hj
                  by_cases hle : j + 1 ≤ r
                  · have hjle : j ≤ r := by omega
                    simp only [cmC, caC, hle, hjle, ↓reduceIte]
                    exact hParrow j hle
                  · have hjeq : j = r := by omega
                    rw [hjeq]
                    simp only [cmC, caC, show ¬ (r + 1 ≤ r) by omega, le_refl, ↓reduceIte]
                    exact hcmNew.1
          obtain ⟨cmC, caC, hC0m, hC0a, hCloc, hCarrow⟩ := hback_ex (m - 1) (by omega)
          -- Convert `(cmC, caC)` indexed by `j = (m - i) % m` back into functions on `R = Finset.univ.image cyc`!
          let R : Finset ι := Finset.univ.image cyc
          let backOf : Fin m → ℕ := fun i => (m - i.1) % m
          have hback_lt : ∀ i : Fin m, backOf i ≤ m - 1 := fun i => by
            dsimp only [backOf]
            have := Nat.mod_lt (m - i.1) (by omega : 0 < m); omega
          have hback_inv : ∀ i : Fin m, (⟨(m - backOf i) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
            intro i; ext; simp only [backOf]
            by_cases hi0 : i.1 = 0
            · rw [hi0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
            · rw [Nat.mod_eq_of_lt (by omega : m - i.1 < m)]
              have : m - (m - i.1) = i.1 := by omega
              rw [this, Nat.mod_eq_of_lt i.2]
          let cmR : ι → C := fun x =>
            if h : ∃ i : Fin m, cyc i = x then
              cmC (backOf (Classical.choose h))
            else Classical.arbitrary C
          let caR : ι → Bool → C := fun x b =>
            if h : ∃ i : Fin m, cyc i = x then
              caC (backOf (Classical.choose h)) b
            else Classical.arbitrary C
          have hcmR_at : ∀ i : Fin m, cmR (cyc i) = cmC (backOf i) := by
            intro i
            have hex : ∃ j : Fin m, cyc j = cyc i := ⟨i, rfl⟩
            simp only [cmR, hex, ↓reduceDIte]
            have heq : Classical.choose hex = i := hcyc_inj (Classical.choose_spec hex)
            rw [heq]
          have hcaR_at : ∀ i : Fin m, ∀ b, caR (cyc i) b = caC (backOf i) b := by
            intro i b
            have hex : ∃ j : Fin m, cyc j = cyc i := ⟨i, rfl⟩
            simp only [caR, hex, ↓reduceDIte]
            have heq : Classical.choose hex = i := hcyc_inj (Classical.choose_spec hex)
            rw [heq]
          refine hpeel R
            (fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hcyc_mem i)
            ⟨cyc i0, Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩⟩
            (fun x hx y b hnx => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              rw [hnextB i] at hnx
              simp only [Option.some.injEq, Prod.mk.injEq] at hnx
              rw [← hnx.1]
              exact Finset.mem_image.mpr ⟨cycNext hm2 i, Finset.mem_univ _, rfl⟩)
            (fun x hx y hpx => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              rw [hpair_none (cyc i) (hcyc_mem i)] at hpx; simp at hpx)
            cmR caR ?_ ?_ ?_ ?_ ?_
          · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            rw [hcmR_at i]
            have hl := (hCloc (backOf i) (hback_lt i)).1
            rwa [hback_inv i] at hl
          · intro x hx b; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            rw [hcaR_at i b]
            have hl := (hCloc (backOf i) (hback_lt i)).2.1 b
            rwa [hback_inv i] at hl
          · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            rw [hcmR_at i, hcaR_at i false, hcaR_at i true]
            exact (hCloc (backOf i) (hback_lt i)).2.2
          · intro x hx y b hnx
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            rw [hnextB i] at hnx
            simp only [Option.some.injEq, Prod.mk.injEq] at hnx
            rcases hnx with ⟨rfl, rfl⟩
            rw [hcmR_at i, hcaR_at (cycNext hm2 i) (nextB i)]
            by_cases hi0 : i.1 = 0
            · have hi_eq : i = i0 := Fin.ext hi0
              subst hi_eq
              have hb0 : backOf i0 = 0 := by simp [backOf, i0]
              rw [hb0, hC0m]
              have hca_mem : caC (backOf (cycNext hm2 i0)) (nextB i0) ∈
                  arm (cyc i1) (nextB i0) := by
                have hl := (hCloc (backOf (cycNext hm2 i0)) (hback_lt (cycNext hm2 i0))).2.1 (nextB i0)
                rwa [hback_inv] at hl
              intro heq; exact hcm0.2 (heq ▸ hca_mem)
            · -- `1 ≤ i.1 < m`, so `backOf i = m - i.1 = backOf (cycNext hm2 i) + 1`!
              have hbi : backOf i = m - i.1 := Nat.mod_eq_of_lt (by omega)
              have hbn : backOf (cycNext hm2 i) = m - i.1 - 1 := by
                simp only [backOf, cycNext]
                by_cases hlast : i.1 + 1 = m
                · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
                · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m),
                      Nat.mod_eq_of_lt (by omega : m - (i.1 + 1) < m)]
                  omega
              have hstep_ar := hCarrow (backOf (cycNext hm2 i)) (by omega)
              have hidx_eq : (⟨(m - (backOf (cycNext hm2 i) + 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
                ext; dsimp
                have : m - (backOf (cycNext hm2 i) + 1) = i.1 := by omega
                rw [this, Nat.mod_eq_of_lt i.2]
              rw [hidx_eq] at hstep_ar
              have hbi_eq : backOf i = backOf (cycNext hm2 i) + 1 := by omega
              rw [hbi_eq]
              exact hstep_ar
          · intro x hx y hpx
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            rw [hpair_none (cyc i) (hcyc_mem i)] at hpx; simp at hpx

end StarDigraph

end LocalListEdgeColouring
