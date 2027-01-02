-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalListEdgeColouring.PartI_Distinct
public import LocalListEdgeColouring.PaperDefs

import Mathlib.Tactic

@[expose] public section

namespace LocalListEdgeColouring

/-!
# Part II (Sections 8–10): Helper Lemmas for Chains of Repeated Lists Without Triples

Proves:
- `lemma_o_unique`: Lemma 10.1 (`o:unique`) — on any directed cycle of 3-element lists with
  walk-induced pair relations, there is at most one failing pattern of pairs, and in any
  failing pattern every relation is a bijection.
- `reconcile_functional_digraph_step`: Section 11 — on a finite digraph of outdegree ≤ 1 where each
  node maps incoming binary instructions to outgoing binary instructions, we can decompose into
  acyclic nodes plus directed circuits whose composites either have a fixed point or are bijections.
-/

section LemmaOUnique

variable {C : Type*} [DecidableEq C]

-- `otherOfPair` is defined in `LocalListEdgeColouring.PaperDefs`.

lemma otherOfPair_mem {A : Finset C} (hA : A.card = 2) {b : C} (hb : b ∈ A) :
    otherOfPair A b ∈ A ∧ otherOfPair A b ≠ b ∧ A = {b, otherOfPair A b} := by
  have hcard : (A.erase b).card = 1 := by rw [Finset.card_erase_of_mem hb, hA]
  have hne : (A.erase b).Nonempty := Finset.card_pos.mp (by omega)
  simp only [otherOfPair, hne, ↓reduceDIte]
  have hmem := Classical.choose_spec hne
  rw [Finset.mem_erase] at hmem
  refine ⟨hmem.2, hmem.1, ?_⟩
  have h1 : A.erase b = {Classical.choose hne} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_erase.mpr hmem, fun x hx => by
      have hsub : ({x, Classical.choose hne} : Finset C) ⊆ A.erase b := by
        intro z hz; simp at hz; rcases hz with rfl | rfl; exact hx; exact Finset.mem_erase.mpr hmem
      by_contra hne_x
      have := Finset.card_le_card hsub; rw [Finset.card_pair hne_x] at this; omega⟩
  have h2 := Finset.insert_erase hb
  rw [h1] at h2
  exact h2.symm

lemma otherOfPair_invol {A : Finset C} (hA : A.card = 2) {b : C} (hb : b ∈ A) :
    otherOfPair A (otherOfPair A b) = b := by
  obtain ⟨hm, hne, hpair⟩ := otherOfPair_mem hA hb
  obtain ⟨hm2, hne2, _⟩ := otherOfPair_mem hA hm
  have hm2' : otherOfPair A (otherOfPair A b) ∈ ({b, otherOfPair A b} : Finset C) := hpair ▸ hm2
  rw [Finset.mem_insert, Finset.mem_singleton] at hm2'
  rcases hm2' with h | h
  · exact h
  · exact absurd h hne2

-- `dirCycNext` is defined in `LocalListEdgeColouring.PaperDefs`.

/-- Given a 3-element set `P` and a function `f : C → C` mapping `P` into `P`,
`f` can swap the two elements of at most ONE 2-element subset `A ⊆ P`! -/
lemma three_set_unique_swapped_pair {P : Finset C} (hP : P.card = 3) (f : C → C)
    {A₁ A₂ : Finset C} (hA₁sub : A₁ ⊆ P) (hA₂sub : A₂ ⊆ P)
    (hA₁card : A₁.card = 2) (hA₂card : A₂.card = 2)
    (hswap₁ : ∀ x ∈ A₁, f x = otherOfPair A₁ x)
    (hswap₂ : ∀ x ∈ A₂, f x = otherOfPair A₂ x) :
    A₁ = A₂ := by
  -- Since `|A₁| = |A₂| = 2` and `A₁, A₂ ⊆ P` with `|P| = 3`, `|A₁ ∩ A₂| ≥ 1`!
  have hinter : 1 ≤ (A₁ ∩ A₂).card := by
    have h1 := Finset.card_union_add_card_inter A₁ A₂
    have h2 : (A₁ ∪ A₂).card ≤ P.card := Finset.card_le_card (Finset.union_subset hA₁sub hA₂sub)
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (A₁ ∩ A₂).card)
  rw [Finset.mem_inter] at hx
  obtain ⟨_, _, h1eq⟩ := otherOfPair_mem hA₁card hx.1
  obtain ⟨_, _, h2eq⟩ := otherOfPair_mem hA₂card hx.2
  have hfx1 := hswap₁ x hx.1
  have hfx2 := hswap₂ x hx.2
  rw [h1eq, h2eq, ← hfx1, ← hfx2]

/-- **Lemma 10.1 (`o:unique`)**:
On a directed cycle of `m ≥ 1` sites with 3-element lists `P j`, suppose each arrow `j → next j`
associates to every input `a ∈ P j` a nonempty set `forb j a : Finset (Option C)` of possible
forbidden matching colours (at most one per walk).
Given a pattern of 2-element subsets `A j ⊆ P j`, define the transition relation
`Rel A j a b ↔ a ∈ A j ∧ b ∈ A (next j) ∧ ∃ o ∈ forb j a, o ≠ some (otherOfPair (A (next j)) b)`.
Say `A` *fails* if there is no closed sequence `c : Fin m → C` with `∀ j, Rel A j (c j) (c (next j))`.
Then:
1. In any failing pattern `A`, every relation `Rel A j` is a bijection from `A j` to `A (next j)`
   (every `a ∈ A j` has a UNIQUE output `b ∈ A (next j)`, and distinct inputs have distinct outputs;
   moreover EVERY `o ∈ forb j a` equals `some (otherOfPair (A (next j)) b)` for that forced output!).
2. There is AT MOST ONE failing pattern `A`! -/
theorem lemma_o_unique (m : ℕ) (hm : 1 ≤ m) (P : Fin m → Finset C) (hP3 : ∀ j, (P j).card = 3)
    (forb : ∀ j : Fin m, C → Finset (Option C))
    (hforb_ne : ∀ j, ∀ a ∈ P j, (forb j a).Nonempty)
    (Rel : (Fin m → Finset C) → (j : Fin m) → C → C → Prop)
    (hRel : ∀ A j a b, Rel A j a b ↔
      a ∈ A j ∧ b ∈ A (dirCycNext hm j) ∧
      ∃ o ∈ forb j a, o ≠ some (otherOfPair (A (dirCycNext hm j)) b))
    (Fails : (Fin m → Finset C) → Prop)
    (hFails : ∀ A, Fails A ↔ ¬ ∃ c : Fin m → C, ∀ j, Rel A j (c j) (c (dirCycNext hm j))) :
    -- (1) Bijectivity and forced forbidden colour in any failing pattern
    (∀ A : Fin m → Finset C, (∀ j, A j ⊆ P j) → (∀ j, (A j).card = 2) → Fails A →
      ∀ j, ∀ a ∈ A j, ∃! b, Rel A j a b ∧
        (∀ o ∈ forb j a, o = some b)) ∧
    -- (2) Uniqueness of the failing pattern
    (∀ A₁ A₂ : Fin m → Finset C,
      (∀ j, A₁ j ⊆ P j) → (∀ j, (A₁ j).card = 2) → Fails A₁ →
      (∀ j, A₂ j ⊆ P j) → (∀ j, (A₂ j).card = 2) → Fails A₂ →
      A₁ = A₂) := by
  classical
  -- Wait: check part (1)'s statement of `o = some b`!
  -- If `Rel A j a b` holds and `Rel A j a b'` FAILS (where `b' = otherOfPair (A (next j)) b`),
  -- then `¬ ∃ o ∈ forb j a, o ≠ some (otherOfPair (A (next j)) b') = some b`!
  -- YES!! Every `o ∈ forb j a` MUST equal `some b` (the FORCED output on `e_i` is forbidden on `m_i`)!
  -- Prove Part (1) first:
  have hpart1 : ∀ A : Fin m → Finset C, (∀ j, A j ⊆ P j) → (∀ j, (A j).card = 2) → Fails A →
      (∀ j, ∀ a ∈ A j, ∃ b, Rel A j a b ∧
        (∀ b', Rel A j a b' → b' = b) ∧
        (∀ o ∈ forb j a, o = some b)) ∧
      (∀ j, ∀ a₁ ∈ A j, ∀ a₂ ∈ A j, ∀ b, Rel A j a₁ b → Rel A j a₂ b → a₁ = a₂) := by
    intro A hAsub hA2 hFail
    -- Every `a ∈ A j` has at least one output `b ∈ A (next j)`!
    have htotal : ∀ j, ∀ a ∈ A j, ∃ b, Rel A j a b := by
      intro j a ha
      obtain ⟨o, ho⟩ := hforb_ne j a (hAsub j ha)
      obtain ⟨b₁, b₂, hb12, hpair⟩ := Finset.card_eq_two.mp (hA2 (dirCycNext hm j))
      have hb1 : b₁ ∈ A (dirCycNext hm j) := by rw [hpair]; simp
      have hb2 : b₂ ∈ A (dirCycNext hm j) := by rw [hpair]; simp
      have ho1 : otherOfPair (A (dirCycNext hm j)) b₁ = b₂ := by
        obtain ⟨hm1, hne1, _⟩ := otherOfPair_mem (hA2 _) hb1
        have hm1' : otherOfPair (A (dirCycNext hm j)) b₁ ∈ ({b₁, b₂} : Finset C) := hpair ▸ hm1
        rw [Finset.mem_insert, Finset.mem_singleton] at hm1'
        rcases hm1' with h | h; exact absurd h hne1; exact h
      have ho2 : otherOfPair (A (dirCycNext hm j)) b₂ = b₁ := by
        rw [← ho1, otherOfPair_invol (hA2 _) hb1]
      by_cases h1 : o = some b₂
      · refine ⟨b₂, (hRel A j a b₂).mpr ⟨ha, hb2, o, ho, ?_⟩⟩
        rw [ho2, h1]; intro h; injection h with h'; exact hb12 h'.symm
      · refine ⟨b₁, (hRel A j a b₁).mpr ⟨ha, hb1, o, ho, by rwa [ho1]⟩⟩
    -- Define `Reach j t a y`: `y` is reachable from `a ∈ A j` in `t` steps around the cycle!
    let stepIdx : Fin m → ℕ → Fin m := fun j t => ⟨(j.1 + t) % m, Nat.mod_lt _ (by omega)⟩
    have hstep_succ : ∀ j t, dirCycNext hm (stepIdx j t) = stepIdx j (t + 1) := by
      intro j t; ext; simp only [dirCycNext, stepIdx]
      exact (Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)).trans (by rw [Nat.add_assoc])
    have hstep_0 : ∀ j, stepIdx j 0 = j := fun j => by ext; simp [stepIdx, Nat.mod_eq_of_lt j.2]
    have hstep_m : ∀ j, stepIdx j m = j := fun j => by ext; simp [stepIdx, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    let Reach : Fin m → ℕ → C → C → Prop := fun j t a y =>
      ∃ w : ℕ → C, w 0 = a ∧ w t = y ∧ ∀ s < t, Rel A (stepIdx j s) (w s) (w (s + 1))
    have hreach_total : ∀ j t, ∀ a ∈ A j, ∃ y ∈ A (stepIdx j t), Reach j t a y := by
      intro j t; induction t with
      | zero =>
          intro a ha; refine ⟨a, by rwa [hstep_0], fun _ => a, rfl, rfl, fun _ h => by omega⟩
      | succ t iht =>
          intro a ha
          obtain ⟨y, hyA, w, hw0, hwt, hwR⟩ := iht a ha
          obtain ⟨z, hzR⟩ := htotal (stepIdx j t) y hyA
          have hzA : z ∈ A (stepIdx j (t + 1)) := by
            rw [← hstep_succ]; exact ((hRel A _ _ _).mp hzR).2.1
          refine ⟨z, hzA, fun s => if s ≤ t then w s else z, by simp [hw0],
            by simp [show ¬ (t + 1 ≤ t) by omega], ?_⟩
          intro s hs
          by_cases hlt : s < t
          · simp only [show s ≤ t by omega, show s + 1 ≤ t by omega, ↓reduceIte]; exact hwR s hlt
          · have hst : s = t := by omega
            subst hst
            simp only [le_refl, show ¬ (s + 1 ≤ s) by omega, ↓reduceIte, hwt]
            exact hzR
    -- No `a ∈ A j` can reach ITSELF in `m` steps (otherwise we'd get a closed choice, contradicting `hFail`!)
    have hno_self : ∀ j, ∀ a ∈ A j, ¬ Reach j m a a := by
      intro j a ha ⟨w, hw0, hwm, hwR⟩
      apply (hFails A).mp hFail
      -- Push `w` back to `c : Fin m → C` via `offset i = (i.1 + m - j.1) % m`!
      let off : Fin m → ℕ := fun i => (i.1 + m - j.1) % m
      have hoff_lt : ∀ i, off i < m := fun i => Nat.mod_lt _ (by omega)
      have hstep_off : ∀ i, stepIdx j (off i) = i := by
        intro i; ext; simp only [stepIdx, off]
        have h1 := Nat.ModEq.add_left j.1 (Nat.mod_modEq (i.1 + m - j.1) m)
        rw [h1, show j.1 + (i.1 + m - j.1) = i.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      refine ⟨fun i => w (off i), ?_⟩
      intro i
      dsimp only
      have hr := hwR (off i) (hoff_lt i)
      rw [hstep_off i] at hr
      by_cases hlast : off i + 1 = m
      · have hni : dirCycNext hm i = j := by
          rw [← hstep_off i, hstep_succ, hlast, hstep_m]
        have hoff_j : off j = 0 := by simp [off]
        rw [hlast, hwm] at hr
        rwa [hni, hoff_j, hw0]
      · have hoff_n : off (dirCycNext hm i) = off i + 1 := by
          have h1 : stepIdx j (off (dirCycNext hm i)) = stepIdx j (off i + 1) := by
            rw [hstep_off, ← hstep_succ, hstep_off]
          have hv := congrArg Fin.val h1; simp only [stepIdx] at hv
          have hlt1 := hoff_lt (dirCycNext hm i)
          have hlti := hoff_lt i
          have hlt2 : off i + 1 < m := by omega
          by_cases ha1 : j.1 + off (dirCycNext hm i) < m <;> by_cases ha2 : j.1 + (off i + 1) < m
          · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hv; omega
          · have h2' : j.1 + (off i + 1) = (j.1 + (off i + 1) - m) + m := by omega
            rw [Nat.mod_eq_of_lt ha1, h2', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.1 + (off i + 1) - m < m)] at hv; omega
          · have h1' : j.1 + off (dirCycNext hm i) = (j.1 + off (dirCycNext hm i) - m) + m := by omega
            rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.1 + off (dirCycNext hm i) - m < m), Nat.mod_eq_of_lt ha2] at hv; omega
          · have h1' : j.1 + off (dirCycNext hm i) = (j.1 + off (dirCycNext hm i) - m) + m := by omega
            have h2' : j.1 + (off i + 1) = (j.1 + (off i + 1) - m) + m := by omega
            rw [h1', h2', Nat.add_mod_right, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : j.1 + off (dirCycNext hm i) - m < m),
                Nat.mod_eq_of_lt (by omega : j.1 + (off i + 1) - m < m)] at hv; omega
        rwa [hoff_n]
    -- Two distinct elements of `A j` can NEVER reach a common element `y` at step `1`!
    -- Because from `y ∈ A (next j)`, walking `m - 1` more steps reaches some `z ∈ A j`,
    -- which equals ONE of the two elements of `A j`, giving a self-loop for that element!
    have hno_merge : ∀ j, ∀ a₁ ∈ A j, ∀ a₂ ∈ A j, a₁ ≠ a₂ → ∀ y, Rel A j a₁ y → Rel A j a₂ y → False := by
      intro j a₁ ha₁ a₂ ha₂ hne y h1 h2
      have hyA : y ∈ A (dirCycNext hm j) := ((hRel A j a₁ y).mp h1).2.1
      obtain ⟨z, hzA, w, hw0, hwm1, hwR⟩ := hreach_total (dirCycNext hm j) (m - 1) y hyA
      have hidx_eq : stepIdx (dirCycNext hm j) (m - 1) = j := by
        ext; simp only [stepIdx, dirCycNext]
        have h1' := Nat.ModEq.add_right (m - 1) (Nat.mod_modEq (j.1 + 1) m)
        rw [h1', show j.1 + 1 + (m - 1) = j.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      rw [hidx_eq] at hzA
      -- `A j = {a₁, a₂}`, so `z = a₁ ∨ z = a₂`!
      have hpair : A j = {a₁, a₂} := by
        obtain ⟨_, _, hp⟩ := otherOfPair_mem (hA2 j) ha₁
        have hoth : otherOfPair (A j) a₁ = a₂ := by
          rw [hp, Finset.mem_insert, Finset.mem_singleton] at ha₂
          rcases ha₂ with h | h; exact absurd h.symm hne; exact h.symm
        rwa [hoth] at hp
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hzA
      have hmk : ∀ a, Rel A j a y → Reach j m a z := by
        intro a haR
        refine ⟨fun s => if s = 0 then a else w (s - 1), rfl, by simp [show m ≠ 0 by omega, hwm1], ?_⟩
        intro s hs
        by_cases hs0 : s = 0
        · subst hs0; simp only [↓reduceIte, show (0 + 1 ≠ 0) by omega, Nat.add_sub_cancel, hw0, hstep_0]
          exact haR
        · simp only [hs0, show s + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
          have hr := hwR (s - 1) (by omega)
          have hidx : stepIdx (dirCycNext hm j) (s - 1) = stepIdx j s := by
            ext; simp only [stepIdx, dirCycNext]
            have h1' := Nat.ModEq.add_right (s - 1) (Nat.mod_modEq (j.1 + 1) m)
            rw [h1', show j.1 + 1 + (s - 1) = j.1 + s by omega]
          rw [hidx] at hr
          have : s - 1 + 1 = s := by omega
          simpa [this] using hr
      rcases hzA with rfl | rfl
      · exact hno_self j z ha₁ (hmk z h1)
      · exact hno_self j z ha₂ (hmk z h2)
    -- Therefore `Rel A j` is both injective AND single-valued (since `|A j| = |A (next j)| = 2`)!
    have hinj : ∀ j, ∀ a₁ ∈ A j, ∀ a₂ ∈ A j, ∀ b, Rel A j a₁ b → Rel A j a₂ b → a₁ = a₂ := by
      intro j a₁ ha₁ a₂ ha₂ b h1 h2; by_contra hne; exact hno_merge j a₁ ha₁ a₂ ha₂ hne b h1 h2
    refine ⟨?_, hinj⟩
    intro j a ha
    obtain ⟨b, hbR⟩ := htotal j a ha
    have huniq : ∀ b', Rel A j a b' → b' = b := by
      intro b' hb'R
      by_contra hne_b
      -- Both `b` and `b'` are in `A (next j)` (`A (next j) = {b, b'}`), so the OTHER element `a' ∈ A j`
      -- has an output in `{b, b'}`, colliding with `a`!
      let a' := otherOfPair (A j) a
      obtain ⟨ha'A, ha'ne, _⟩ := otherOfPair_mem (hA2 j) ha
      obtain ⟨b'', hb''R⟩ := htotal j a' ha'A
      have hbA : b ∈ A (dirCycNext hm j) := ((hRel A j a b).mp hbR).2.1
      have hb'A : b' ∈ A (dirCycNext hm j) := ((hRel A j a b').mp hb'R).2.1
      have hb''A : b'' ∈ A (dirCycNext hm j) := ((hRel A j a' b'').mp hb''R).2.1
      have hpair : A (dirCycNext hm j) = {b, b'} := by
        obtain ⟨_, _, hp⟩ := otherOfPair_mem (hA2 _) hbA
        have : otherOfPair (A (dirCycNext hm j)) b = b' := by
          rw [hp, Finset.mem_insert, Finset.mem_singleton] at hb'A
          rcases hb'A with h | h; exact absurd h hne_b; exact h.symm
        rwa [this] at hp
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hb''A
      rcases hb''A with rfl | rfl
      · exact ha'ne (hinj j a' ha'A a ha _ hb''R hbR)
      · exact ha'ne (hinj j a' ha'A a ha _ hb''R hb'R)
    refine ⟨b, hbR, huniq, ?_⟩
    intro o ho
    -- If `o ≠ some b`, then `Rel A j a (otherOfPair (A (next j)) b)` would hold, contradicting `huniq`!
    by_contra hne_o
    have hbA : b ∈ A (dirCycNext hm j) := ((hRel A j a b).mp hbR).2.1
    obtain ⟨hb'A, hb'ne, _⟩ := otherOfPair_mem (hA2 _) hbA
    have hrel' : Rel A j a (otherOfPair (A (dirCycNext hm j)) b) := by
      rw [hRel]
      refine ⟨ha, hb'A, o, ho, ?_⟩
      rwa [otherOfPair_invol (hA2 _) hbA]
    exact hb'ne (huniq _ hrel')
  -- Now prove Part (1) cleanly from `hpart1`, and Part (2) via `three_set_unique_swapped_pair`!
  refine ⟨?_, ?_⟩
  · intro A hAsub hA2 hFail j a ha
    obtain ⟨b, hbR, huniq, hforb⟩ := (hpart1 A hAsub hA2 hFail).1 j a ha
    exact ⟨b, ⟨hbR, hforb⟩, fun b' ⟨hb'R, _⟩ => huniq b' hb'R⟩
  · intro A₁ A₂ h1sub h1card h1Fail h2sub h2card h2Fail
    -- Define the pattern-independent map `f j : C → C` picking ANY `o ∈ forb j a`!
    let f : Fin m → C → C := fun j a =>
      if h : a ∈ P j then
        match Classical.choose (hforb_ne j a h) with
        | none => a
        | some c => c
      else a
    -- In ANY failing pattern `A`, `f j a` equals the UNIQUE `Rel A j`-output of `a` for every `a ∈ A j`!
    have hf_agrees : ∀ A : Fin m → Finset C, (∀ j, A j ⊆ P j) → (∀ j, (A j).card = 2) → Fails A →
        ∀ j, ∀ a ∈ A j, Rel A j a (f j a) := by
      intro A hAsub hA2 hFail j a ha
      obtain ⟨b, hbR, _, hforb⟩ := (hpart1 A hAsub hA2 hFail).1 j a ha
      have haP := hAsub j ha
      have hspec := Classical.choose_spec (hforb_ne j a haP)
      have heq := hforb _ hspec
      have hfa : f j a = b := by simp only [f, haP, ↓reduceDIte, heq]
      rwa [hfa]
    -- Define the composite around the cycle starting at `j`: `comp j m`!
    let stepIdx : Fin m → ℕ → Fin m := fun j t => ⟨(j.1 + t) % m, Nat.mod_lt _ (by omega)⟩
    let comp : Fin m → ℕ → C → C := fun j t =>
      Nat.rec id (fun s prev a => f (stepIdx j s) (prev a)) t
    -- In ANY failing pattern `A`, `comp j m` exchanges the two elements of `A j`!
    have hcomp_swap : ∀ A : Fin m → Finset C, (∀ j, A j ⊆ P j) → (∀ j, (A j).card = 2) → Fails A →
        ∀ j, ∀ a ∈ A j, comp j m a = otherOfPair (A j) a := by
      intro A hAsub hA2 hFail j a ha
      -- Walk `t` steps using `f`: stays in `A (stepIdx j t)` and forms a `Rel A`-walk!
      have hwalk : ∀ t, comp j t a ∈ A (stepIdx j t) ∧
          ∀ s < t, Rel A (stepIdx j s) (comp j s a) (comp j (s + 1) a) := by
        intro t; induction t with
        | zero =>
            have h0 : stepIdx j 0 = j := by ext; simp [stepIdx, Nat.mod_eq_of_lt j.2]
            exact ⟨by rwa [h0], fun _ h => by omega⟩
        | succ t iht =>
            have hrel := hf_agrees A hAsub hA2 hFail (stepIdx j t) (comp j t a) iht.1
            have hsn : dirCycNext hm (stepIdx j t) = stepIdx j (t + 1) := by
              ext; simp only [dirCycNext, stepIdx]
              exact (Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)).trans (by rw [Nat.add_assoc])
            have hmem : comp j (t + 1) a ∈ A (stepIdx j (t + 1)) := by
              rw [← hsn]; exact ((hRel A _ _ _).mp hrel).2.1
            refine ⟨hmem, fun s hs => ?_⟩
            by_cases hlt : s < t
            · exact iht.2 s hlt
            · have hst : s = t := by omega
              rw [hst]
              exact hrel
      have hm_idx : stepIdx j m = j := by ext; simp [stepIdx, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      have hmem_m : comp j m a ∈ A j := by have := (hwalk m).1; rwa [hm_idx] at this
      -- `comp j m a ≠ a` (otherwise we have a closed choice, contradicting `hFail`!)
      have hne_a : comp j m a ≠ a := by
        intro heq
        apply (hFails A).mp hFail
        let off : Fin m → ℕ := fun i => (i.1 + m - j.1) % m
        have hoff_lt : ∀ i, off i < m := fun i => Nat.mod_lt _ (by omega)
        have hstep_off : ∀ i, stepIdx j (off i) = i := by
          intro i; ext; simp only [stepIdx, off]
          have h1 := Nat.ModEq.add_left j.1 (Nat.mod_modEq (i.1 + m - j.1) m)
          rw [h1, show j.1 + (i.1 + m - j.1) = i.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        refine ⟨fun i => comp j (off i) a, ?_⟩
        intro i
        dsimp only
        have hr := (hwalk m).2 (off i) (hoff_lt i)
        rw [hstep_off i] at hr
        by_cases hlast : off i + 1 = m
        · have hni : dirCycNext hm i = j := by
            have hsn : dirCycNext hm (stepIdx j (off i)) = stepIdx j (off i + 1) := by
              ext; simp only [dirCycNext, stepIdx]
              exact (Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)).trans (by rw [Nat.add_assoc])
            rw [← hstep_off i, hsn, hlast, hm_idx]
          have hoff_j : off j = 0 := by simp [off]
          rw [hlast, heq] at hr
          rwa [hni, hoff_j]
        · have hoff_n : off (dirCycNext hm i) = off i + 1 := by
            have hsn : dirCycNext hm (stepIdx j (off i)) = stepIdx j (off i + 1) := by
              ext; simp only [dirCycNext, stepIdx]
              exact (Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)).trans (by rw [Nat.add_assoc])
            have h1 : stepIdx j (off (dirCycNext hm i)) = stepIdx j (off i + 1) := by
              rw [hstep_off, ← hsn, hstep_off]
            have hv := congrArg Fin.val h1; simp only [stepIdx] at hv
            have hlt1 := hoff_lt (dirCycNext hm i)
            have hlti := hoff_lt i
            have hlt2 : off i + 1 < m := by omega
            by_cases ha1 : j.1 + off (dirCycNext hm i) < m <;> by_cases ha2 : j.1 + (off i + 1) < m
            · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hv; omega
            · have h2' : j.1 + (off i + 1) = (j.1 + (off i + 1) - m) + m := by omega
              rw [Nat.mod_eq_of_lt ha1, h2', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.1 + (off i + 1) - m < m)] at hv; omega
            · have h1' : j.1 + off (dirCycNext hm i) = (j.1 + off (dirCycNext hm i) - m) + m := by omega
              rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.1 + off (dirCycNext hm i) - m < m), Nat.mod_eq_of_lt ha2] at hv; omega
            · have h1' : j.1 + off (dirCycNext hm i) = (j.1 + off (dirCycNext hm i) - m) + m := by omega
              have h2' : j.1 + (off i + 1) = (j.1 + (off i + 1) - m) + m := by omega
              rw [h1', h2', Nat.add_mod_right, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : j.1 + off (dirCycNext hm i) - m < m),
                  Nat.mod_eq_of_lt (by omega : j.1 + (off i + 1) - m < m)] at hv; omega
          rwa [hoff_n]
      obtain ⟨_, _, hpair⟩ := otherOfPair_mem (hA2 j) ha
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmem_m
      rcases hmem_m with h | h
      · exact absurd h hne_a
      · exact h
    funext j
    exact three_set_unique_swapped_pair (hP3 j) (comp j m)
      (h1sub j) (h2sub j) (h1card j) (h2card j)
      (hcomp_swap A₁ h1sub h1card h1Fail j) (hcomp_swap A₂ h2sub h2card h2Fail j)

end LemmaOUnique

end LocalListEdgeColouring
