-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalListEdgeColouring.PartVIII_Requests
public import LocalListEdgeColouring.PartVIII_Sharp

import Mathlib.Tactic

@[expose] public section

namespace LocalListEdgeColouring

/-!
# Part VIII (Sections 47 & 49): Exact Request Parity Test, Protecting Requests,
and Sharp One-Third Bounds

Proves:
- `even_changes_of_two_values`: any cyclic sequence over ≤ 2 values has an even number of changes
- `cycle_requests_iff`: exact iff parity test for prescribed requests on a directed even cycle
- `proposition_65_1_requests` (Proposition `z:prop:requests`)
- `corollary_65_2_slots` (Corollary `z:cor:slots`)
- `theorem_67_1_third_bounds` (Theorem `z:thm:third`)
- `corollary_67_2_smaller` (Corollary `z:cor:smaller`)
-/

section TwoValueChanges

variable {C : Type*} [DecidableEq C]

/-- Any cyclic sequence of length `k ≥ 1` taking at most two values has an even number of changes. -/
lemma even_changes_of_two_values {k : ℕ} (hk : 1 ≤ k) (f : Fin k → C)
    (a b : C) (hab : ∀ i : Fin k, f i = a ∨ f i = b) :
    (Finset.univ.filter (fun i : Fin k => f i ≠ f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)).card % 2 = 0 := by
  classical
  -- Map `f i` to `Bool`: `g i = decide (f i = a)`. Since `f i ∈ {a, b}`, `f i ≠ f j ↔ g i ≠ g j`!
  let g : Fin k → Bool := fun i => decide (f i = a)
  have hiff : ∀ i j : Fin k, f i ≠ f j ↔ g i ≠ g j := by
    intro i j
    rcases hab i with hi | hi <;> rcases hab j with hj | hj <;>
      by_cases heq : a = b <;> simp_all [g, eq_comm]
  -- Count changes along prefix `0..t`: `g t = xor (g 0) (decide (changes_up_to t % 2 = 1))`.
  have hprefix : ∀ t : ℕ, (ht : t ≤ k) →
      let cnt := ((Finset.range t).filter (fun i =>
        if h : i < k then g ⟨i, h⟩ ≠ g ⟨(i + 1) % k, Nat.mod_lt _ (by omega)⟩ else False)).card
      g ⟨t % k, Nat.mod_lt _ (by omega)⟩ = xor (g ⟨0, by omega⟩) (decide (cnt % 2 = 1)) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ r ihr =>
        intro hr
        have hprev := ihr (by omega)
        have hrl : r < k := by omega
        have hrmod : r % k = r := Nat.mod_eq_of_lt hrl
        have hcard : ((Finset.range (r + 1)).filter (fun i =>
            if h : i < k then g ⟨i, h⟩ ≠ g ⟨(i + 1) % k, Nat.mod_lt _ (by omega)⟩ else False)).card =
            ((Finset.range r).filter (fun i =>
            if h : i < k then g ⟨i, h⟩ ≠ g ⟨(i + 1) % k, Nat.mod_lt _ (by omega)⟩ else False)).card +
            (if g ⟨r, hrl⟩ ≠ g ⟨(r + 1) % k, Nat.mod_lt _ (by omega)⟩ then 1 else 0) := by
          rw [Finset.range_add_one, Finset.filter_insert]
          have hnot : r ∉ (Finset.range r).filter (fun i =>
              if h : i < k then g ⟨i, h⟩ ≠ g ⟨(i + 1) % k, Nat.mod_lt _ (by omega)⟩ else False) := by
            simp
          simp only [hrl, ↓reduceDIte]
          split_ifs with hchg
          · rw [Finset.card_insert_of_notMem hnot]
          · simp
        simp only [hrmod] at hprev
        dsimp only
        rw [hcard]
        split_ifs with hchg
        · cases hg1 : g ⟨r, hrl⟩ <;> cases hg2 : g ⟨(r + 1) % k, Nat.mod_lt _ (by omega)⟩
          · rw [hg1, hg2] at hchg; exact absurd rfl hchg
          · rw [hg1] at hprev; symm at hprev ⊢
            cases hg0 : g ⟨0, by omega⟩ <;>
              simp only [hg0, Bool.false_xor, Bool.true_xor, Bool.not_eq_true', Bool.not_eq_false',
                decide_eq_true_eq, decide_eq_false_iff_not] at hprev ⊢ <;> omega
          · rw [hg1] at hprev; symm at hprev ⊢
            cases hg0 : g ⟨0, by omega⟩ <;>
              simp only [hg0, Bool.false_xor, Bool.true_xor, Bool.not_eq_true', Bool.not_eq_false',
                decide_eq_true_eq, decide_eq_false_iff_not] at hprev ⊢ <;> omega
          · rw [hg1, hg2] at hchg; exact absurd rfl hchg
        · rw [Nat.add_zero]
          push Not at hchg
          rw [← hchg]; exact hprev
  have hfull := hprefix k (le_refl k)
  simp only [Nat.mod_self] at hfull
  have hcnt_eq : ((Finset.range k).filter (fun i =>
      if h : i < k then g ⟨i, h⟩ ≠ g ⟨(i + 1) % k, Nat.mod_lt _ (by omega)⟩ else False)).card =
      (Finset.univ.filter (fun i : Fin k => f i ≠ f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)).card := by
    apply Finset.card_bij (fun i hi => ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      have hlt : i < k := Finset.mem_range.mp hi.1
      refine ⟨Finset.mem_univ _, (hiff ⟨i, hlt⟩ ⟨(i + 1) % k, Nat.mod_lt _ (by omega)⟩).mpr ?_⟩
      simpa [hlt] using hi.2
    · intro i₁ _ i₂ _ h; exact congrArg Fin.val h
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, ?_⟩, Fin.ext rfl⟩
      simp only [j.2, ↓reduceDIte]
      exact (hiff j ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).mp hj.2
  rw [hcnt_eq] at hfull
  cases h0 : g ⟨0, by omega⟩ <;> simp [h0] at hfull <;> omega

end TwoValueChanges

/-!
## Cycle-Level Exact Parity Theorem (`cycle_requests_iff`)
-/

section CycleRequests

variable {C : Type*} [DecidableEq C]

-- `sortedReqList` and `sortedReqList_length` are defined in `LocalListEdgeColouring.PaperDefs`.

lemma sortedReqList_strictMono {m : ℕ} (R : Finset (Fin m)) :
    ∀ i j (hi : i < (sortedReqList R).length) (hj : j < (sortedReqList R).length),
      i < j → ((sortedReqList R)[i]'hi).1 < ((sortedReqList R)[j]'hj).1 := by
  have hpw := Finset.pairwise_sort R (· ≤ ·)
  have hnd := R.sort_nodup (· ≤ ·)
  intro i j hi hj hij
  have hle : (sortedReqList R)[i]'hi ≤ (sortedReqList R)[j]'hj :=
    List.pairwise_iff_getElem.mp hpw i j hi hj hij
  have hne : (sortedReqList R)[i]'hi ≠ (sortedReqList R)[j]'hj := by
    intro heq
    have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
    dsimp at this; omega
  exact lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)

-- `cycleGapLen` is defined in `LocalListEdgeColouring.PaperDefs`.

lemma cycleGapLen_pos {m : ℕ} (hm : 2 ≤ m) (R : Finset (Fin m)) (hR : R.Nonempty)
    (idx : Fin (sortedReqList R).length) :
    1 ≤ cycleGapLen R hR idx := by
  simp only [cycleGapLen]
  split_ifs with hk1
  · omega
  · have hk : 2 ≤ (sortedReqList R).length := by
      have hpos : 0 < (sortedReqList R).length := by rw [sortedReqList_length]; exact Finset.card_pos.mpr hR
      omega
    by_cases hlast : idx.1 + 1 = (sortedReqList R).length
    · have hmod : (idx.1 + 1) % (sortedReqList R).length = 0 := by rw [hlast, Nat.mod_self]
      simp only [hmod]
      have hlt : ((sortedReqList R)[0]'(by omega)).1 < ((sortedReqList R)[idx.1]'idx.2).1 :=
        sortedReqList_strictMono R 0 idx.1 (by omega) idx.2 (by omega)
      have ha : ((sortedReqList R)[idx.1]'idx.2).1 < m := ((sortedReqList R)[idx.1]'idx.2).2
      have hsub : ((sortedReqList R)[0]'(by omega)).1 + m - ((sortedReqList R)[idx.1]'idx.2).1 < m := by omega
      rw [Nat.mod_eq_of_lt hsub]; omega
    · have hnxt : idx.1 + 1 < (sortedReqList R).length := by omega
      have hmod : (idx.1 + 1) % (sortedReqList R).length = idx.1 + 1 := Nat.mod_eq_of_lt hnxt
      simp only [hmod]
      have hlt : ((sortedReqList R)[idx.1]'idx.2).1 < ((sortedReqList R)[idx.1 + 1]'hnxt).1 :=
        sortedReqList_strictMono R idx.1 (idx.1 + 1) idx.2 hnxt (by omega)
      have hb : ((sortedReqList R)[idx.1 + 1]'hnxt).1 < m := ((sortedReqList R)[idx.1 + 1]'hnxt).2
      have h1 : ((sortedReqList R)[idx.1 + 1]'hnxt).1 + m - ((sortedReqList R)[idx.1]'idx.2).1 =
          (((sortedReqList R)[idx.1 + 1]'hnxt).1 - ((sortedReqList R)[idx.1]'idx.2).1) + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

lemma cycleGapLen_sum {m : ℕ} (hm : 2 ≤ m) (R : Finset (Fin m)) (hR : R.Nonempty) :
    ∑ idx : Fin (sortedReqList R).length, cycleGapLen R hR idx = m := by
  let rL := sortedReqList R
  let k := rL.length
  have hk_pos : 0 < k := by dsimp [k, rL]; rw [sortedReqList_length]; exact Finset.card_pos.mpr hR
  by_cases hk1 : k = 1
  · have hk1' : (sortedReqList R).length = 1 := hk1
    have hconst : ∀ idx : Fin (sortedReqList R).length, cycleGapLen R hR idx = m := by
      intro idx; simp [cycleGapLen, hk1']
    rw [Finset.sum_congr rfl (fun idx _ => hconst idx), Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    change k • m = m; rw [hk1, one_smul]
  · have hk1' : (sortedReqList R).length ≠ 1 := hk1
    have hk2 : 2 ≤ k := by omega
    have hval : ∀ idx : Fin k,
        cycleGapLen R hR idx =
          if h : idx.1 + 1 < k then (rL[idx.1 + 1]'h).1 - (rL[idx.1]'idx.2).1
          else (rL[0]'hk_pos).1 + m - (rL[idx.1]'idx.2).1 := by
      intro idx
      simp only [cycleGapLen, hk1', ↓reduceIte]
      by_cases h : idx.1 + 1 < k
      · simp only [h, ↓reduceDIte]
        have hmod : (idx.1 + 1) % (sortedReqList R).length = idx.1 + 1 := Nat.mod_eq_of_lt h
        simp only [hmod]
        have hlt : (rL[idx.1]'idx.2).1 < (rL[idx.1 + 1]'h).1 :=
          sortedReqList_strictMono R idx.1 (idx.1 + 1) idx.2 h (by omega)
        have hb : (rL[idx.1 + 1]'h).1 < m := (rL[idx.1 + 1]'h).2
        have h1 : (rL[idx.1 + 1]'h).1 + m - (rL[idx.1]'idx.2).1 =
            ((rL[idx.1 + 1]'h).1 - (rL[idx.1]'idx.2).1) + m := by omega
        change (((rL[idx.1 + 1]'h).1 + m - (rL[idx.1]'idx.2).1) % m) = _
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (rL[idx.1 + 1]'h).1 - (rL[idx.1]'idx.2).1 < m)]
      · simp only [h, ↓reduceDIte]
        have hlast : idx.1 + 1 = (sortedReqList R).length := by change idx.1 + 1 = k; omega
        have hmod : (idx.1 + 1) % (sortedReqList R).length = 0 := by rw [hlast, Nat.mod_self]
        simp only [hmod]
        have hlt : (rL[0]'hk_pos).1 < (rL[idx.1]'idx.2).1 :=
          sortedReqList_strictMono R 0 idx.1 hk_pos idx.2 (by omega)
        have ha : (rL[idx.1]'idx.2).1 < m := (rL[idx.1]'idx.2).2
        change (((rL[0]'hk_pos).1 + m - (rL[idx.1]'idx.2).1) % m) = _
        rw [Nat.mod_eq_of_lt (by omega : (rL[0]'hk_pos).1 + m - (rL[idx.1]'idx.2).1 < m)]
    -- Telescope the prefix sum `0 .. t`!
    have htele : ∀ t : ℕ, (ht : t < k) →
        ∑ i ∈ Finset.range t, (if h : i + 1 < k then (rL[i + 1]'h).1 - (rL[i]'(by omega)).1 else 0) =
        (rL[t]'ht).1 - (rL[0]'hk_pos).1 := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ r ihr =>
          intro hr
          rw [Finset.sum_range_succ, ihr (by omega)]
          simp only [hr, ↓reduceDIte]
          have h0r : (rL[0]'hk_pos).1 ≤ (rL[r]'(by omega)).1 := by
            by_cases hr0 : r = 0
            · subst hr0; exact le_refl _
            · exact le_of_lt (sortedReqList_strictMono R 0 r hk_pos (by change r < k; omega) (by omega))
          have hrr1 : (rL[r]'(by omega)).1 < (rL[r + 1]'hr).1 :=
            sortedReqList_strictMono R r (r + 1) (by change r < k; omega) hr (by omega)
          omega
    change ∑ idx : Fin k, cycleGapLen R hR idx = m
    have hsum_range : ∑ idx : Fin k, cycleGapLen R hR idx =
        ∑ i ∈ Finset.range k, (if hi : i < k then cycleGapLen R hR ⟨i, hi⟩ else 0) := by
      symm
      refine Finset.sum_bij (fun i hi => ⟨i, Finset.mem_range.mp hi⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun idx _ => ⟨idx.1, Finset.mem_range.mpr idx.2, Fin.ext rfl⟩)
        (fun i hi => by simp [Finset.mem_range.mp hi])
    rw [hsum_range]
    have hrange_eq : Finset.range k = insert (k - 1) (Finset.range (k - 1)) := by
      rw [← Finset.range_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [hrange_eq, Finset.sum_insert (by simp)]
    have hlast_term : (if hi : k - 1 < k then cycleGapLen R hR ⟨k - 1, hi⟩ else 0) =
        (rL[0]'hk_pos).1 + m - (rL[k - 1]'(by omega)).1 := by
      simp only [show k - 1 < k by omega, ↓reduceDIte, hval ⟨k - 1, by omega⟩, show ¬ (k - 1 + 1 < k) by omega]
    rw [hlast_term]
    have hprefix_eq : ∑ x ∈ Finset.range (k - 1), (if hi : x < k then cycleGapLen R hR ⟨x, hi⟩ else 0) =
        ∑ x ∈ Finset.range (k - 1), (if h : x + 1 < k then (rL[x + 1]'h).1 - (rL[x]'(by omega)).1 else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxl : x < k - 1 := Finset.mem_range.mp hx
      simp only [show x < k by omega, show x + 1 < k by omega, ↓reduceDIte, hval ⟨x, by omega⟩]
    rw [hprefix_eq, htele (k - 1) (by omega)]
    have h0last : (rL[0]'hk_pos).1 < (rL[k - 1]'(by omega)).1 :=
      sortedReqList_strictMono R 0 (k - 1) hk_pos (by change k - 1 < k; omega) (by omega)
    have hlast_lt : (rL[k - 1]'(by omega)).1 < m := (rL[k - 1]'(by omega)).2
    omega

-- `cycleGapStart`, `cycleGapStop`, `cycleGapLists`, `CycleAllGapsRigid`, `cycleChangeCount` are in `PaperDefs`.

/-- Every edge index `p : Fin m` falls in a unique gap `(idx, j)` with `p = (start idx + j) % m`. -/
lemma cycle_gap_partition {m : ℕ} (hm : 2 ≤ m) (R : Finset (Fin m)) (hR : R.Nonempty) :
    ∀ p : Fin m, ∃! (pair : Σ idx : Fin (sortedReqList R).length, Fin (cycleGapLen R hR idx)),
      ((cycleGapStart R pair.1).1 + pair.2.1) % m = p.1 := by
  classical
  let rL := sortedReqList R
  let k := rL.length
  have hk_pos : 0 < k := by dsimp [k, rL]; rw [sortedReqList_length]; exact Finset.card_pos.mpr hR
  -- Define the map `Φ : (Σ idx, Fin (cycleGapLen idx)) → Fin m` and show it is injective;
  -- since domain card = ∑ gapLen = m = codomain card, it is bijective!
  let Φ : (Σ idx : Fin k, Fin (cycleGapLen R hR idx)) → Fin m :=
    fun pair => ⟨((cycleGapStart R pair.1).1 + pair.2.1) % m, Nat.mod_lt _ (by omega)⟩
  have hcard_dom : Fintype.card (Σ idx : Fin k, Fin (cycleGapLen R hR idx)) = m := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact cycleGapLen_sum hm R hR
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨idx₁, j₁⟩ ⟨idx₂, j₂⟩ heq
    have hval : ((rL[idx₁.1]'idx₁.2).1 + j₁.1) % m = ((rL[idx₂.1]'idx₂.2).1 + j₂.1) % m :=
      congrArg Fin.val heq
    by_cases hk1 : k = 1
    · have hk1' : (sortedReqList R).length = 1 := hk1
      have hidx : idx₁ = idx₂ := Fin.ext (by omega)
      subst hidx
      have hj1m : j₁.1 < m := by have := j₁.2; simp only [cycleGapLen, hk1', ↓reduceIte] at this; exact this
      have hj2m : j₂.1 < m := by have := j₂.2; simp only [cycleGapLen, hk1', ↓reduceIte] at this; exact this
      have hmod : j₁.1 = j₂.1 := by
        have ha : (rL[idx₁.1]'idx₁.2).1 < m := (rL[idx₁.1]'idx₁.2).2
        by_cases c1 : (rL[idx₁.1]'idx₁.2).1 + j₁.1 < m <;>
          by_cases c2 : (rL[idx₁.1]'idx₁.2).1 + j₂.1 < m
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hval; omega
        · have h2 : (rL[idx₁.1]'idx₁.2).1 + j₂.1 = ((rL[idx₁.1]'idx₁.2).1 + j₂.1 - m) + m := by omega
          rw [Nat.mod_eq_of_lt c1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (rL[idx₁.1]'idx₁.2).1 + j₂.1 - m < m)] at hval; omega
        · have h1 : (rL[idx₁.1]'idx₁.2).1 + j₁.1 = ((rL[idx₁.1]'idx₁.2).1 + j₁.1 - m) + m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (rL[idx₁.1]'idx₁.2).1 + j₁.1 - m < m), Nat.mod_eq_of_lt c2] at hval; omega
        · have h1 : (rL[idx₁.1]'idx₁.2).1 + j₁.1 = ((rL[idx₁.1]'idx₁.2).1 + j₁.1 - m) + m := by omega
          have h2 : (rL[idx₁.1]'idx₁.2).1 + j₂.1 = ((rL[idx₁.1]'idx₁.2).1 + j₂.1 - m) + m := by omega
          rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : (rL[idx₁.1]'idx₁.2).1 + j₁.1 - m < m),
              Nat.mod_eq_of_lt (by omega : (rL[idx₁.1]'idx₁.2).1 + j₂.1 - m < m)] at hval; omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hmod))
    · have hk1' : (sortedReqList R).length ≠ 1 := hk1
      have hrange : ∀ (idx : Fin k) (j : Fin (cycleGapLen R hR idx)),
          (∀ (hlt : idx.1 + 1 < k), (rL[idx.1]'idx.2).1 ≤ (Φ ⟨idx, j⟩).1 ∧
            (Φ ⟨idx, j⟩).1 < (rL[idx.1 + 1]'hlt).1 ∧
            (Φ ⟨idx, j⟩).1 = (rL[idx.1]'idx.2).1 + j.1) ∧
          (idx.1 + 1 = k → ((rL[idx.1]'idx.2).1 ≤ (Φ ⟨idx, j⟩).1 ∨ (Φ ⟨idx, j⟩).1 < (rL[0]'hk_pos).1)) := by
        intro idx j
        have hjlt := j.2
        simp only [cycleGapLen, hk1', ↓reduceIte] at hjlt
        refine ⟨?_, ?_⟩
        · intro hlt
          have hmod : (idx.1 + 1) % (sortedReqList R).length = idx.1 + 1 := Nat.mod_eq_of_lt hlt
          simp only [hmod] at hjlt
          have hmono : (rL[idx.1]'idx.2).1 < (rL[idx.1 + 1]'hlt).1 :=
            sortedReqList_strictMono R idx.1 (idx.1 + 1) idx.2 hlt (by omega)
          have hb : (rL[idx.1 + 1]'hlt).1 < m := (rL[idx.1 + 1]'hlt).2
          have h1 : (rL[idx.1 + 1]'hlt).1 + m - (rL[idx.1]'idx.2).1 =
              ((rL[idx.1 + 1]'hlt).1 - (rL[idx.1]'idx.2).1) + m := by omega
          change j.1 < ((rL[idx.1 + 1]'hlt).1 + m - (rL[idx.1]'idx.2).1) % m at hjlt
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (rL[idx.1 + 1]'hlt).1 - (rL[idx.1]'idx.2).1 < m)] at hjlt
          have hsum : (rL[idx.1]'idx.2).1 + j.1 < m := by omega
          have hφ : (Φ ⟨idx, j⟩).1 = (rL[idx.1]'idx.2).1 + j.1 := Nat.mod_eq_of_lt hsum
          omega
        · intro hlast
          have hmod : (idx.1 + 1) % (sortedReqList R).length = 0 := by
            have : idx.1 + 1 = (sortedReqList R).length := hlast
            rw [this, Nat.mod_self]
          simp only [hmod] at hjlt
          have hmono : (rL[0]'hk_pos).1 < (rL[idx.1]'idx.2).1 :=
            sortedReqList_strictMono R 0 idx.1 hk_pos idx.2 (by omega)
          have ha : (rL[idx.1]'idx.2).1 < m := (rL[idx.1]'idx.2).2
          change j.1 < ((rL[0]'hk_pos).1 + m - (rL[idx.1]'idx.2).1) % m at hjlt
          rw [Nat.mod_eq_of_lt (by omega : (rL[0]'hk_pos).1 + m - (rL[idx.1]'idx.2).1 < m)] at hjlt
          by_cases hsum : (rL[idx.1]'idx.2).1 + j.1 < m
          · left; change (rL[idx.1]'idx.2).1 ≤ ((rL[idx.1]'idx.2).1 + j.1) % m
            rw [Nat.mod_eq_of_lt hsum]; omega
          · right; change ((rL[idx.1]'idx.2).1 + j.1) % m < (rL[0]'hk_pos).1
            have h1 : (rL[idx.1]'idx.2).1 + j.1 = ((rL[idx.1]'idx.2).1 + j.1 - m) + m := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (rL[idx.1]'idx.2).1 + j.1 - m < m)]; omega
      have hidx_eq : idx₁ = idx₂ := by
        by_contra hne
        wlog hlt : idx₁.1 < idx₂.1 generalizing idx₁ idx₂ j₁ j₂
        · exact this idx₂ j₂ idx₁ j₁ heq.symm hval.symm (Ne.symm hne) (by omega)
        have hr1 := (hrange idx₁ j₁).1 (by omega)
        have h1_lt : (Φ ⟨idx₁, j₁⟩).1 < (rL[idx₂.1]'idx₂.2).1 := by
          by_cases hadj : idx₁.1 + 1 = idx₂.1
          · have : (rL[idx₁.1 + 1]'(by omega)).1 = (rL[idx₂.1]'idx₂.2).1 := by simp [hadj]
            omega
          · have hmono : (rL[idx₁.1 + 1]'(by omega)).1 < (rL[idx₂.1]'idx₂.2).1 :=
              sortedReqList_strictMono R (idx₁.1 + 1) idx₂.1 (by change idx₁.1 + 1 < k; omega) idx₂.2 (by omega)
            omega
        have h0_le : (rL[0]'hk_pos).1 ≤ (Φ ⟨idx₁, j₁⟩).1 := by
          by_cases hi0 : idx₁.1 = 0
          · have : (rL[idx₁.1]'idx₁.2).1 = (rL[0]'hk_pos).1 := by simp [hi0]
            omega
          · have hmono : (rL[0]'hk_pos).1 < (rL[idx₁.1]'idx₁.2).1 :=
              sortedReqList_strictMono R 0 idx₁.1 hk_pos idx₁.2 (by omega)
            omega
        by_cases h2lt : idx₂.1 + 1 < k
        · have hr2 := (hrange idx₂ j₂).1 h2lt
          rw [heq] at h1_lt; omega
        · have hr2 := (hrange idx₂ j₂).2 (by omega)
          rw [heq] at h1_lt h0_le
          omega
      subst hidx_eq
      have hj1m : j₁.1 < m := by
        have hle : cycleGapLen R hR idx₁ ≤ ∑ i : Fin k, cycleGapLen R hR i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        rw [cycleGapLen_sum hm R hR] at hle
        exact lt_of_lt_of_le j₁.2 hle
      have hj2m : j₂.1 < m := by
        have hle : cycleGapLen R hR idx₁ ≤ ∑ i : Fin k, cycleGapLen R hR i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        rw [cycleGapLen_sum hm R hR] at hle
        exact lt_of_lt_of_le j₂.2 hle
      have ha : (rL[idx₁.1]'idx₁.2).1 < m := (rL[idx₁.1]'idx₁.2).2
      have hjeq : j₁.1 = j₂.1 := by
        by_cases c1 : (rL[idx₁.1]'idx₁.2).1 + j₁.1 < m <;>
          by_cases c2 : (rL[idx₁.1]'idx₁.2).1 + j₂.1 < m
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hval; omega
        · have h2 : (rL[idx₁.1]'idx₁.2).1 + j₂.1 = ((rL[idx₁.1]'idx₁.2).1 + j₂.1 - m) + m := by omega
          rw [Nat.mod_eq_of_lt c1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
        · have h1 : (rL[idx₁.1]'idx₁.2).1 + j₁.1 = ((rL[idx₁.1]'idx₁.2).1 + j₁.1 - m) + m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at hval; omega
        · have h1 : (rL[idx₁.1]'idx₁.2).1 + j₁.1 = ((rL[idx₁.1]'idx₁.2).1 + j₁.1 - m) + m := by omega
          have h2 : (rL[idx₁.1]'idx₁.2).1 + j₂.1 = ((rL[idx₁.1]'idx₁.2).1 + j₂.1 - m) + m := by omega
          rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hjeq))
  have hΦ_bij : Function.Bijective Φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hΦ_inj, by rw [hcard_dom, Fintype.card_fin]⟩
  intro p
  obtain ⟨pair, hpair⟩ := hΦ_bij.2 p
  refine ⟨pair, congrArg Fin.val hpair, fun pair' hpair' => hΦ_inj (Fin.ext (hpair'.trans (congrArg Fin.val hpair).symm))⟩

/-- Exact index arithmetic: the end of gap `idx` (`start idx + gapLen idx`) equals `stop idx (mod m)`. -/
lemma cycleGap_end_mod {m : ℕ} (hm : 2 ≤ m) (R : Finset (Fin m)) (hR : R.Nonempty)
    (idx : Fin (sortedReqList R).length) :
    ((cycleGapStart R idx).1 + cycleGapLen R hR idx) % m = (cycleGapStop R hR idx).1 := by
  simp only [cycleGapStart, cycleGapStop, cycleGapLen]
  split_ifs with hk1
  · have hidx : idx.1 = 0 := by omega
    have h0 : (0 + 1) % (sortedReqList R).length = 0 := by simp [hk1]
    simp only [hidx, h0, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt ((sortedReqList R)[0]'_).2
  · have ha : ((sortedReqList R)[idx.1]'idx.2).1 < m := ((sortedReqList R)[idx.1]'idx.2).2
    have hmod_lt : (idx.1 + 1) % (sortedReqList R).length < (sortedReqList R).length :=
      Nat.mod_lt _ (by rw [sortedReqList_length]; exact Finset.card_pos.mpr hR)
    have hb : ((sortedReqList R)[(idx.1 + 1) % (sortedReqList R).length]'hmod_lt).1 < m :=
      ((sortedReqList R)[(idx.1 + 1) % (sortedReqList R).length]'hmod_lt).2
    have h1 : ((sortedReqList R)[idx.1]'idx.2).1 +
        (((sortedReqList R)[(idx.1 + 1) % (sortedReqList R).length]'hmod_lt).1 + m - ((sortedReqList R)[idx.1]'idx.2).1) % m ≡
        ((sortedReqList R)[idx.1]'idx.2).1 +
        (((sortedReqList R)[(idx.1 + 1) % (sortedReqList R).length]'hmod_lt).1 + m - ((sortedReqList R)[idx.1]'idx.2).1) [MOD m] :=
      Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
    have h2 : ((sortedReqList R)[idx.1]'idx.2).1 +
        (((sortedReqList R)[(idx.1 + 1) % (sortedReqList R).length]'hmod_lt).1 + m - ((sortedReqList R)[idx.1]'idx.2).1) =
        ((sortedReqList R)[(idx.1 + 1) % (sortedReqList R).length]'hmod_lt).1 + m := by omega
    rw [Nat.ModEq] at h1
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

/-- Exact iff parity characterization for prescribed requests on a single directed even cycle
(the core of Proposition `z:prop:requests`). -/
theorem cycle_requests_iff {m : ℕ} (hm : 2 ≤ m) (heven : m % 2 = 0)
    (L : Fin m → Finset C) (hL : ∀ i, 2 ≤ (L i).card)
    (R : Finset (Fin m)) (hR : R.Nonempty)
    (req : Fin m → C) (hreq : ∀ i ∈ R, req i ∈ L i) :
    (∃ c : Fin m → C,
      (∀ i, c i ∈ L i) ∧
      (∀ i : Fin m, c i ≠ c (cycNext hm i)) ∧
      (∀ i ∈ R, c (cycPrev hm i) = req i ∨ c i = req i)) ↔
    (CycleAllGapsRigid hm L R hR req → cycleChangeCount R hR req % 2 = 0) := by
  classical
  let rL := sortedReqList R
  let k := rL.length
  have hk_pos : 0 < k := by dsimp [k, rL]; rw [sortedReqList_length]; exact Finset.card_pos.mpr hR
  have hstart_mem : ∀ idx : Fin k, cycleGapStart R idx ∈ R := by
    intro idx; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem idx.2)
  have hstart_req : ∀ idx : Fin k, req (cycleGapStart R idx) ∈ cycleGapLists hm L R hR idx ⟨0, cycleGapLen_pos hm R hR idx⟩ := by
    intro idx
    simp only [cycleGapLists, Nat.add_zero]
    have hmod : (cycleGapStart R idx).1 % m = (cycleGapStart R idx).1 := Nat.mod_eq_of_lt (cycleGapStart R idx).2
    have hfin : (⟨(cycleGapStart R idx).1 % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = cycleGapStart R idx := Fin.ext hmod
    rw [hfin]; exact hreq _ (hstart_mem idx)
  have hprev_eq : ∀ idx : Fin k,
      (⟨((cycleGapStart R idx).1 + (cycleGapLen R hR idx - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
      cycPrev hm (cycleGapStop R hR idx) := by
    intro idx
    apply Function.LeftInverse.injective (cycPrev_next hm)
    rw [cycNext_prev]
    ext
    simp only [cycNext]
    have h1 : (((cycleGapStart R idx).1 + (cycleGapLen R hR idx - 1)) % m + 1) % m =
        ((cycleGapStart R idx).1 + (cycleGapLen R hR idx - 1) + 1) % m :=
      Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
    rw [h1]
    have hpos := cycleGapLen_pos hm R hR idx
    have h2 : (cycleGapStart R idx).1 + (cycleGapLen R hR idx - 1) + 1 =
        (cycleGapStart R idx).1 + cycleGapLen R hR idx := by omega
    rw [h2]
    exact cycleGap_end_mod hm R hR idx
  constructor
  · -- `(→)`: If a valid colouring `c` exists and all gaps are rigid, sum of XORs around the cycle is 0!
    rintro ⟨c, hcL, hcP, hcReq⟩ hAllRigid
    let bit : Fin k → Bool := fun idx => decide (c (cycPrev hm (cycleGapStart R idx)) = req (cycleGapStart R idx))
    let delta : Fin k → ℕ := fun idx =>
      cycleGapLen R hR idx + if req (cycleGapStart R idx) = req (cycleGapStop R hR idx) then 0 else 1
    have hstep_bit : ∀ idx : Fin k,
        bit ⟨(idx.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ = xor (bit idx) (decide (delta idx % 2 = 1)) := by
      intro idx
      have htrans : GapValidTrans (cycleGapLen R hR idx) (cycleGapLen_pos hm R hR idx)
          (cycleGapLists hm L R hR idx) (req (cycleGapStart R idx)) (req (cycleGapStop R hR idx))
          (bit idx) (bit ⟨(idx.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) := by
        refine ⟨fun j => c ⟨((cycleGapStart R idx).1 + j.1) % m, Nat.mod_lt _ (by omega)⟩, ?_, ?_, ?_, ?_⟩
        · intro j; exact hcL _
        · intro j hj
          dsimp only
          have hnxt : cycNext hm ⟨((cycleGapStart R idx).1 + j) % m, Nat.mod_lt _ (by omega)⟩ =
              ⟨((cycleGapStart R idx).1 + (j + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
            ext; simp only [cycNext]
            have h1 := Nat.ModEq.add_right 1 (Nat.mod_modEq ((cycleGapStart R idx).1 + j) m)
            rw [Nat.ModEq] at h1; rw [h1]; ring_nf
          rw [← hnxt]; exact hcP _
        · dsimp only
          have h0eq : (⟨((cycleGapStart R idx).1 + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = cycleGapStart R idx := by
            ext; simp [Nat.mod_eq_of_lt (cycleGapStart R idx).2]
          rw [h0eq]
          cases hb : bit idx
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hne : c (cycPrev hm (cycleGapStart R idx)) ≠ req (cycleGapStart R idx) := by
              simpa [bit] using hb
            exact (hcReq _ (hstart_mem idx)).resolve_left hne
          · simp only [↓reduceIte]
            have heq : c (cycPrev hm (cycleGapStart R idx)) = req (cycleGapStart R idx) := by
              simpa [bit] using hb
            rw [← heq]
            have hpr := hcP (cycPrev hm (cycleGapStart R idx))
            rw [cycNext_prev] at hpr; exact hpr.symm
        · dsimp only
          rw [hprev_eq idx]
          change c (cycPrev hm (cycleGapStop R hR idx)) = req (cycleGapStop R hR idx) ↔
            decide (c (cycPrev hm (cycleGapStop R hR idx)) = req (cycleGapStop R hR idx)) = true
          simp
      exact (rigid_gap_trans (cycleGapLen R hR idx) (cycleGapLen_pos hm R hR idx)
        (cycleGapLists hm L R hR idx) (req (cycleGapStart R idx)) (req (cycleGapStop R hR idx))
        (fun j => hL _) (hstart_req idx) (hAllRigid idx) _ _).mp htrans
    -- Telescope `bit` from `0` around to `k`: `bit (t % k) = xor (bit 0) (decide ((∑_{i < t} delta i) % 2 = 1))`!
    have htele : ∀ t : ℕ, t ≤ k →
        bit ⟨t % k, Nat.mod_lt _ hk_pos⟩ =
        xor (bit ⟨0, hk_pos⟩) (decide ((∑ i ∈ Finset.range t, if hi : i < k then delta ⟨i, hi⟩ else 0) % 2 = 1)) := by
      intro t; induction t with
      | zero => intro _; simp
      | succ r ihr =>
          intro hr
          have hp := ihr (by omega)
          have hrl : r < k := by omega
          have hrm : r % k = r := Nat.mod_eq_of_lt hrl
          simp only [hrm] at hp
          rw [Finset.sum_range_succ, dif_pos hrl]
          have hs := hstep_bit ⟨r, hrl⟩
          rw [hs, hp]
          cases bit ⟨0, hk_pos⟩ <;>
            by_cases h1 : (∑ i ∈ Finset.range r, if hi : i < k then delta ⟨i, hi⟩ else 0) % 2 = 1 <;>
            by_cases h2 : delta ⟨r, hrl⟩ % 2 = 1 <;>
            simp_all <;> omega
    have hfull := htele k (le_refl k)
    simp only [Nat.mod_self] at hfull
    have hsum_even : (∑ i ∈ Finset.range k, if hi : i < k then delta ⟨i, hi⟩ else 0) % 2 = 0 := by
      cases h0 : bit ⟨0, hk_pos⟩ <;> simp [h0] at hfull <;> omega
    have hsum_eq : ∑ i ∈ Finset.range k, (if hi : i < k then delta ⟨i, hi⟩ else 0) =
        (∑ idx : Fin k, cycleGapLen R hR idx) + cycleChangeCount R hR req := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < k then delta ⟨i, hi⟩ else 0)]
      have h1 : ∑ idx : Fin k, (if hi : idx.1 < k then delta ⟨idx.1, hi⟩ else 0) =
          ∑ idx : Fin k, (cycleGapLen R hR idx + if req (cycleGapStart R idx) = req (cycleGapStop R hR idx) then 0 else 1) := by
        apply Finset.sum_congr rfl; intro idx _; simp [delta, idx.2]
      rw [h1, Finset.sum_add_distrib]
      congr 1
      simp only [cycleChangeCount, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro idx _; by_cases h : req (cycleGapStart R idx) = req (cycleGapStop R hR idx) <;> simp [h]
    rw [hsum_eq, cycleGapLen_sum hm R hR] at hsum_even
    omega
  · -- `(←)`: Build a valid `bit : Fin k → Bool` and matching gap colourings, then glue via `cycle_gap_partition`!
    intro hcond
    -- Helper: given `bit : Fin k → Bool` and valid transitions on every gap `idx`, assemble `c : Fin m → C`!
    have hassemble : ∀ (bit : Fin k → Bool),
        (∀ idx : Fin k, GapValidTrans (cycleGapLen R hR idx) (cycleGapLen_pos hm R hR idx)
          (cycleGapLists hm L R hR idx) (req (cycleGapStart R idx)) (req (cycleGapStop R hR idx))
          (bit idx) (bit ⟨(idx.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)) →
        ∃ c : Fin m → C,
          (∀ i, c i ∈ L i) ∧
          (∀ i : Fin m, c i ≠ c (cycNext hm i)) ∧
          (∀ i ∈ R, c (cycPrev hm i) = req i ∨ c i = req i) := by
      intro bit htrans
      let gapC : ∀ idx : Fin k, Fin (cycleGapLen R hR idx) → C := fun idx => Classical.choose (htrans idx)
      let c : Fin m → C := fun p =>
        let pair := Classical.choose (cycle_gap_partition hm R hR p)
        gapC pair.1 pair.2
      have hc_at : ∀ (idx : Fin k) (j : Fin (cycleGapLen R hR idx)),
          c ⟨((cycleGapStart R idx).1 + j.1) % m, Nat.mod_lt _ (by omega)⟩ = gapC idx j := by
        intro idx j
        let p : Fin m := ⟨((cycleGapStart R idx).1 + j.1) % m, Nat.mod_lt _ (by omega)⟩
        have huniq := (Classical.choose_spec (cycle_gap_partition hm R hR p)).2 ⟨idx, j⟩ rfl
        simp only [c]
        have heq : Classical.choose (cycle_gap_partition hm R hR p) = ⟨idx, j⟩ := huniq.symm
        rw [heq]
      refine ⟨c, ?_, ?_, ?_⟩
      · intro p
        obtain ⟨⟨idx, j⟩, hp, _⟩ := cycle_gap_partition hm R hR p
        have hpeq : p = ⟨((cycleGapStart R idx).1 + j.1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext hp.symm
        rw [hpeq, hc_at idx j]
        exact (Classical.choose_spec (htrans idx)).1 j
      · intro p
        obtain ⟨⟨idx, j⟩, hp, _⟩ := cycle_gap_partition hm R hR p
        have hpeq : p = ⟨((cycleGapStart R idx).1 + j.1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext hp.symm
        rw [hpeq, hc_at idx j]
        by_cases hjlast : j.1 + 1 < cycleGapLen R hR idx
        · have hnxt : cycNext hm ⟨((cycleGapStart R idx).1 + j.1) % m, Nat.mod_lt _ (by omega)⟩ =
              ⟨((cycleGapStart R idx).1 + (j.1 + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
            ext; simp only [cycNext]
            have h1 := Nat.ModEq.add_right 1 (Nat.mod_modEq ((cycleGapStart R idx).1 + j.1) m)
            rw [Nat.ModEq] at h1; rw [h1]; ring_nf
          rw [hnxt, hc_at idx ⟨j.1 + 1, hjlast⟩]
          exact (Classical.choose_spec (htrans idx)).2.1 j.1 hjlast
        · have hjeq : j = ⟨cycleGapLen R hR idx - 1, by have := cycleGapLen_pos hm R hR idx; omega⟩ :=
            Fin.ext (by dsimp; have := j.2; omega)
          rw [hjeq]
          have hp_is_prev := hprev_eq idx
          have hnxt : cycNext hm ⟨((cycleGapStart R idx).1 + (cycleGapLen R hR idx - 1)) % m, Nat.mod_lt _ (by omega)⟩ =
              cycleGapStop R hR idx := by
            rw [hp_is_prev, cycNext_prev]
          let idx' : Fin k := ⟨(idx.1 + 1) % k, Nat.mod_lt _ hk_pos⟩
          have hstop_is_start : cycleGapStop R hR idx =
              ⟨((cycleGapStart R idx').1 + 0) % m, Nat.mod_lt _ (by omega)⟩ := by
            ext; simp only [cycleGapStop, cycleGapStart, idx', Nat.add_zero]
            exact (Nat.mod_eq_of_lt (cycleGapStart R idx').2).symm
          rw [hnxt, hstop_is_start, hc_at idx' ⟨0, cycleGapLen_pos hm R hR idx'⟩]
          have hout : (gapC idx ⟨cycleGapLen R hR idx - 1, by have := cycleGapLen_pos hm R hR idx; omega⟩ =
              req (cycleGapStart R idx')) ↔ bit idx' = true :=
            (Classical.choose_spec (htrans idx)).2.2.2
          have hin : (if bit idx' then gapC idx' ⟨0, cycleGapLen_pos hm R hR idx'⟩ ≠ req (cycleGapStart R idx')
              else gapC idx' ⟨0, cycleGapLen_pos hm R hR idx'⟩ = req (cycleGapStart R idx')) :=
            (Classical.choose_spec (htrans idx')).2.2.1
          cases hb : bit idx'
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hin hout
            rw [hin]; exact fun heq => hout.mp heq
          · simp only [hb, ↓reduceIte] at hin hout
            rw [hout.mpr trivial]; exact hin.symm
      · intro i hi
        have himem : i ∈ rL := (Finset.mem_sort (· ≤ ·)).mpr hi
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem himem
        let idx : Fin k := ⟨t, ht⟩
        let idxPrev : Fin k := ⟨(t + k - 1) % k, Nat.mod_lt _ hk_pos⟩
        have hidxPrev_next : (idxPrev.1 + 1) % k = t := by
          simp only [idxPrev]
          by_cases ht0 : t = 0
          · rw [ht0]; simp only [Nat.zero_add]
            rw [Nat.mod_eq_of_lt (by omega : k - 1 < k)]
            have : k - 1 + 1 = k := by omega
            rw [this, Nat.mod_self]
          · have h1 : t + k - 1 = (t - 1) + k := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t - 1 < k)]
            have h2 : t - 1 + 1 = t := by omega
            rw [h2, Nat.mod_eq_of_lt ht]
        have hidxPrev_next' : (idxPrev.1 + 1) % (sortedReqList R).length = t := hidxPrev_next
        have hstart_eq : (rL[t]'ht) = ⟨((cycleGapStart R idx).1 + 0) % m, Nat.mod_lt _ (by omega)⟩ := by
          ext; simp only [cycleGapStart, idx, rL, Nat.add_zero]
          exact (Nat.mod_eq_of_lt (cycleGapStart R idx).2).symm
        have hprev_start : cycPrev hm (rL[t]'ht) =
            ⟨((cycleGapStart R idxPrev).1 + (cycleGapLen R hR idxPrev - 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
          rw [hprev_eq idxPrev]
          congr 1; simp [cycleGapStop, rL, hidxPrev_next']
        cases hb : bit idx
        · right
          conv_lhs => rw [hstart_eq, hc_at idx ⟨0, cycleGapLen_pos hm R hR idx⟩]
          have hin : (if bit idx then gapC idx ⟨0, cycleGapLen_pos hm R hR idx⟩ ≠ req (cycleGapStart R idx)
              else gapC idx ⟨0, cycleGapLen_pos hm R hR idx⟩ = req (cycleGapStart R idx)) :=
            (Classical.choose_spec (htrans idx)).2.2.1
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hin
          exact hin
        · left
          rw [hprev_start, hc_at idxPrev ⟨cycleGapLen R hR idxPrev - 1, by have := cycleGapLen_pos hm R hR idxPrev; omega⟩]
          have hout : (gapC idxPrev ⟨cycleGapLen R hR idxPrev - 1, by have := cycleGapLen_pos hm R hR idxPrev; omega⟩ =
              req (cycleGapStop R hR idxPrev)) ↔ bit ⟨(idxPrev.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ = true :=
            (Classical.choose_spec (htrans idxPrev)).2.2.2
          have hfin : (⟨(idxPrev.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = idx := Fin.ext hidxPrev_next
          have hbit_eq : bit ⟨(idxPrev.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ = true := by rw [hfin]; exact hb
          rw [hbit_eq] at hout
          have hstop_eq : cycleGapStop R hR idxPrev = rL[t]'ht := by simp [cycleGapStop, rL, hidxPrev_next']
          rw [hstop_eq] at hout
          exact hout.mpr rfl
    -- Now split into Case A (all gaps rigid) and Case B (some gap non-rigid)!
    by_cases hAllRigid : CycleAllGapsRigid hm L R hR req
    · have hchg_even : cycleChangeCount R hR req % 2 = 0 := hcond hAllRigid
      let delta : Fin k → ℕ := fun idx =>
        cycleGapLen R hR idx + if req (cycleGapStart R idx) = req (cycleGapStop R hR idx) then 0 else 1
      let bit : Fin k → Bool := fun idx =>
        decide ((∑ i ∈ Finset.range idx.1, if hi : i < k then delta ⟨i, hi⟩ else 0) % 2 = 1)
      apply hassemble bit
      intro idx
      rw [rigid_gap_trans (cycleGapLen R hR idx) (cycleGapLen_pos hm R hR idx)
        (cycleGapLists hm L R hR idx) (req (cycleGapStart R idx)) (req (cycleGapStop R hR idx))
        (fun j => hL _) (hstart_req idx) (hAllRigid idx)]
      by_cases hlast : idx.1 + 1 < k
      · have hmod : (idx.1 + 1) % k = idx.1 + 1 := Nat.mod_eq_of_lt hlast
        simp only [bit, hmod, Finset.sum_range_succ, dif_pos idx.2]
        by_cases h1 : (∑ i ∈ Finset.range idx.1, if hi : i < k then delta ⟨i, hi⟩ else 0) % 2 = 1 <;>
          by_cases h2 : delta idx % 2 = 1 <;> simp_all [delta] <;> omega
      · have hidx_last : idx.1 + 1 = k := by omega
        have hmod : (idx.1 + 1) % k = 0 := by rw [hidx_last, Nat.mod_self]
        have htot : (∑ i ∈ Finset.range k, if hi : i < k then delta ⟨i, hi⟩ else 0) % 2 = 0 := by
          have hsum_eq : ∑ i ∈ Finset.range k, (if hi : i < k then delta ⟨i, hi⟩ else 0) =
              (∑ j : Fin k, cycleGapLen R hR j) + cycleChangeCount R hR req := by
            rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < k then delta ⟨i, hi⟩ else 0)]
            have h1 : ∑ j : Fin k, (if hi : j.1 < k then delta ⟨j.1, hi⟩ else 0) =
                ∑ j : Fin k, (cycleGapLen R hR j + if req (cycleGapStart R j) = req (cycleGapStop R hR j) then 0 else 1) := by
              apply Finset.sum_congr rfl; intro j _; simp [delta, j.2]
            rw [h1, Finset.sum_add_distrib]; congr 1
            simp only [cycleChangeCount, Finset.card_filter]
            apply Finset.sum_congr rfl
            intro j _; by_cases h : req (cycleGapStart R j) = req (cycleGapStop R hR j) <;> simp [h]
          rw [hsum_eq, cycleGapLen_sum hm R hR]; omega
        have hrange_k : Finset.range k = insert idx.1 (Finset.range idx.1) := by
          rw [← Finset.range_add_one, hidx_last]
        rw [hrange_k, Finset.sum_insert (by simp), dif_pos idx.2] at htot
        simp only [bit, hmod, Finset.range_zero, Finset.sum_empty, Nat.zero_mod, zero_ne_one, decide_false]
        by_cases h1 : (∑ i ∈ Finset.range idx.1, if hi : i < k then delta ⟨i, hi⟩ else 0) % 2 = 1 <;>
          by_cases h2 : delta idx % 2 = 1 <;> simp_all [delta] <;> omega
    · -- Case B: Some gap `idx₀` is NOT rigid!
      unfold CycleAllGapsRigid at hAllRigid
      push Not at hAllRigid
      obtain ⟨idx₀, hnr⟩ := hAllRigid
      obtain ⟨outBit₀, houtF, houtT⟩ := nonrigid_gap_common_out (cycleGapLen R hR idx₀)
        (cycleGapLen_pos hm R hR idx₀) (cycleGapLists hm L R hR idx₀)
        (req (cycleGapStart R idx₀)) (req (cycleGapStop R hR idx₀))
        (fun j => hL _) (hstart_req idx₀) hnr
      -- Every gap has SOME valid output bit for ANY input bit (via `greedy_walk_from`)!
      have hsome_out : ∀ (idx : Fin k) (inB : Bool),
          ∃ outB : Bool, GapValidTrans (cycleGapLen R hR idx) (cycleGapLen_pos hm R hR idx)
            (cycleGapLists hm L R hR idx) (req (cycleGapStart R idx)) (req (cycleGapStop R hR idx)) inB outB := by
        intro idx inB
        have hfirst : ∃ x ∈ cycleGapLists hm L R hR idx ⟨0, cycleGapLen_pos hm R hR idx⟩,
            if inB then x ≠ req (cycleGapStart R idx) else x = req (cycleGapStart R idx) := by
          cases inB
          · exact ⟨req (cycleGapStart R idx), hstart_req idx, rfl⟩
          · have hpos : 0 < ((cycleGapLists hm L R hR idx ⟨0, cycleGapLen_pos hm R hR idx⟩).erase
                (req (cycleGapStart R idx))).card := by
              have h1 := Finset.pred_card_le_card_erase
                (s := cycleGapLists hm L R hR idx ⟨0, cycleGapLen_pos hm R hR idx⟩)
                (a := req (cycleGapStart R idx))
              have h2 : 2 ≤ (cycleGapLists hm L R hR idx ⟨0, cycleGapLen_pos hm R hR idx⟩).card :=
                hL ⟨((cycleGapStart R idx).1 + 0) % m, Nat.mod_lt _ (by omega)⟩
              omega
            obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
            rw [Finset.mem_erase] at hx
            exact ⟨x, hx.2, hx.1⟩
        obtain ⟨x, hxL, hxB⟩ := hfirst
        obtain ⟨c, hcL, hcP, hc0⟩ := greedy_walk_from (cycleGapLen R hR idx) (cycleGapLen_pos hm R hR idx)
          (cycleGapLists hm L R hR idx) (fun j => hL _) x hxL
        refine ⟨decide (c ⟨cycleGapLen R hR idx - 1, by have := cycleGapLen_pos hm R hR idx; omega⟩ =
          req (cycleGapStop R hR idx)), c, hcL, hcP, ?_, by simp⟩
        rw [hc0]; exact hxB
      -- Propagate greedily starting from `startIdx = (idx₀ + 1) % k` with `outBit₀` for `k - 1` steps!
      let rotIdx : ℕ → Fin k := fun t => ⟨(idx₀.1 + 1 + t) % k, Nat.mod_lt _ hk_pos⟩
      let walkBit : ℕ → Bool := fun t =>
        Nat.rec outBit₀ (fun r cur => Classical.choose (hsome_out (rotIdx r) cur)) t
      have hwalk_step : ∀ r, GapValidTrans (cycleGapLen R hR (rotIdx r)) (cycleGapLen_pos hm R hR (rotIdx r))
          (cycleGapLists hm L R hR (rotIdx r)) (req (cycleGapStart R (rotIdx r))) (req (cycleGapStop R hR (rotIdx r)))
          (walkBit r) (walkBit (r + 1)) :=
        fun r => Classical.choose_spec (hsome_out (rotIdx r) (walkBit r))
      let unrot : Fin k → ℕ := fun idx => (idx.1 + k - (idx₀.1 + 1) % k) % k
      have hrot_unrot : ∀ idx : Fin k, rotIdx (unrot idx) = idx := by
        intro idx; ext; simp only [rotIdx, unrot]
        have h1 : idx₀.1 + 1 + (idx.1 + k - (idx₀.1 + 1) % k) % k ≡
            (idx₀.1 + 1) % k + (idx.1 + k - (idx₀.1 + 1) % k) [MOD k] :=
          Nat.ModEq.add (Nat.mod_modEq _ _).symm (Nat.mod_modEq _ _)
        have hlt : (idx₀.1 + 1) % k < k := Nat.mod_lt _ hk_pos
        have h2 : (idx₀.1 + 1) % k + (idx.1 + k - (idx₀.1 + 1) % k) = idx.1 + k := by omega
        rw [Nat.ModEq] at h1; rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt idx.2]
      let bit : Fin k → Bool := fun idx => walkBit (unrot idx)
      apply hassemble bit
      intro idx
      by_cases h0 : idx = idx₀
      · subst idx
        have hnxt_unrot : unrot ⟨(idx₀.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ = 0 := by
          simp only [unrot]
          have hlt : (idx₀.1 + 1) % k < k := Nat.mod_lt _ hk_pos
          have : (idx₀.1 + 1) % k + k - (idx₀.1 + 1) % k = k := by omega
          rw [this, Nat.mod_self]
        have hbit_nxt : bit ⟨(idx₀.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ = outBit₀ := by
          simp [bit, hnxt_unrot, walkBit]
        rw [hbit_nxt]
        cases bit idx₀
        · exact houtF
        · exact houtT
      · -- `unrot idx < k - 1`, so `unrot ((idx + 1) % k) = unrot idx + 1`!
        have hu_lt : unrot idx < k - 1 := by
          have hlt : unrot idx < k := Nat.mod_lt _ hk_pos
          by_contra hge
          have heq : unrot idx = k - 1 := by omega
          apply h0
          have hru := hrot_unrot idx
          rw [heq] at hru
          rw [← hru]; ext; simp only [rotIdx]
          have h1 : idx₀.1 + 1 + (k - 1) = idx₀.1 + k := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt idx₀.2]
        have hu_nxt : unrot ⟨(idx.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ = unrot idx + 1 := by
          have hru := hrot_unrot idx
          have hmod_lt : (idx₀.1 + 1) % k < k := Nat.mod_lt _ hk_pos
          simp only [unrot]
          have h1 : ((idx.1 + 1) % k + k - (idx₀.1 + 1) % k) =
              ((idx.1 + 1) % k + (k - (idx₀.1 + 1) % k)) := by omega
          have h2 : (idx.1 + 1) % k + (k - (idx₀.1 + 1) % k) ≡
              (idx.1 + 1) + (k - (idx₀.1 + 1) % k) [MOD k] :=
            Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
          have h3 : (idx.1 + 1) + (k - (idx₀.1 + 1) % k) = (idx.1 + k - (idx₀.1 + 1) % k) + 1 := by omega
          have h4 : (idx.1 + k - (idx₀.1 + 1) % k) + 1 ≡
              (idx.1 + k - (idx₀.1 + 1) % k) % k + 1 [MOD k] :=
            Nat.ModEq.add_right 1 (Nat.mod_modEq _ _).symm
          have h5 : ((idx.1 + 1) % k + k - (idx₀.1 + 1) % k) % k =
              ((idx.1 + k - (idx₀.1 + 1) % k) % k + 1) % k := by
            rw [h1]; exact (h2.trans (by rw [h3]; exact h4))
          rw [h5]
          exact Nat.mod_eq_of_lt (by change (idx.1 + k - (idx₀.1 + 1) % k) % k < k - 1 at hu_lt; omega)
        have hs := hwalk_step (unrot idx)
        rw [hrot_unrot idx] at hs
        simpa [bit, hu_nxt] using hs

end CycleRequests

end LocalListEdgeColouring
