-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalListEdgeColouring.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Tactic

/-!
# Core Multigraph Lemmas, Oriented Max-Degree-Two Subgraphs, and Run Lemma

Proves Lemma 3.2 (`n:runs`) on directed paths and cycles, maximum-degree-two
path/cycle decomposition (`maxDegTwo_decomp`), and oriented subgraph
decomposition (`oriented_decomp`).
-/

@[expose] public section

namespace LocalListEdgeColouring

namespace Multigraph

variable {V E C : Type*}

lemma reachableIn_symm {G : Multigraph V E} {S : Finset E} {u v : V}
    (h : G.ReachableIn S u v) : G.ReachableIn S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      rcases hstep with ⟨e, he, hend⟩
      exact (Relation.ReflTransGen.single ⟨e, he, by rw [Sym2.eq_swap]; exact hend⟩).trans ih

/-- Two matchings have bipartite union (paths and even cycles). -/
lemma isMatching_card_le_one [DecidableEq V] {G : Multigraph V E} {N : Finset E}
    (hN : G.IsMatching N) (v : V) : (G.incEdgesIn N v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  rw [mem_incEdgesIn] at he₁ he₂
  exact hN v e₁ e₂ he₁.1 he₂.1 he₁.2 he₂.2

lemma isMatching_union_deg_le_two [DecidableEq V] [DecidableEq E] {G : Multigraph V E}
    {M₁ M₂ : Finset E} (h₁ : G.IsMatching M₁) (h₂ : G.IsMatching M₂) (v : V) :
    G.degreeIn (M₁ ∪ M₂) v ≤ 2 := by
  have hsub : G.incEdgesIn (M₁ ∪ M₂) v ⊆ G.incEdgesIn M₁ v ∪ G.incEdgesIn M₂ v := by
    intro e he
    rw [mem_incEdgesIn, Finset.mem_union] at he
    rw [Finset.mem_union, mem_incEdgesIn, mem_incEdgesIn]
    rcases he.1 with h | h
    · exact Or.inl ⟨h, he.2⟩
    · exact Or.inr ⟨h, he.2⟩
  calc G.degreeIn (M₁ ∪ M₂) v
      ≤ (G.incEdgesIn M₁ v ∪ G.incEdgesIn M₂ v).card := Finset.card_le_card hsub
    _ ≤ (G.incEdgesIn M₁ v).card + (G.incEdgesIn M₂ v).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (isMatching_card_le_one h₁ v) (isMatching_card_le_one h₂ v)

end Multigraph

/-!
## Lemma 3.2 (`n:runs`): Retaining alternate choices on directed paths and cycles
-/

section Runs

variable {C : Type*} [DecidableEq C]

/-- Greedy path colouring: given lists of size ≥ 2 and a request per edge, we can
properly colour a path of length `n` so that edge `0` gets `req 0` and every
internal vertex `i+1` sees `req (i+1)` on either edge `i` or edge `i+1`. -/
lemma path_runs_exists (n : ℕ) (L : Fin n → Finset C) (req : Fin n → C)
    (hL : ∀ i, 2 ≤ (L i).card) (hreq : ∀ i, req i ∈ L i) :
    ∃ c : Fin n → C,
      (∀ i, c i ∈ L i) ∧
      (∀ i (hi : i + 1 < n), c ⟨i, by omega⟩ ≠ c ⟨i + 1, hi⟩) ∧
      (∀ (h0 : 0 < n), c ⟨0, h0⟩ = req ⟨0, h0⟩) ∧
      (∀ i (hi : i + 1 < n), c ⟨i, by omega⟩ = req ⟨i + 1, hi⟩ ∨ c ⟨i + 1, hi⟩ = req ⟨i + 1, hi⟩) := by
  induction n with
  | zero =>
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ hi => by omega,
        fun h0 => by omega, fun _ hi => by omega⟩
  | succ m ih =>
      cases m with
      | zero =>
          refine ⟨fun _ => req 0, ?_, fun _ hi => by omega, fun _ => rfl, fun _ hi => by omega⟩
          intro i
          have : i = 0 := Fin.ext (by omega)
          subst this; exact hreq 0
      | succ k =>
          let L' : Fin (k + 1) → Finset C := fun i => L ⟨i.1, by omega⟩
          let req' : Fin (k + 1) → C := fun i => req ⟨i.1, by omega⟩
          obtain ⟨c', hc'L, hc'prop, hc'0, hc'req⟩ :=
            ih L' req' (fun i => hL ⟨i.1, by omega⟩) (fun i => hreq ⟨i.1, by omega⟩)
          have hcard : 1 ≤ ((L ⟨k + 1, by omega⟩).erase (c' ⟨k, by omega⟩)).card := by
            have h1 := Finset.card_erase_le (s := L ⟨k + 1, by omega⟩) (a := c' ⟨k, by omega⟩)
            have h2 := hL ⟨k + 1, by omega⟩
            have h3 := Finset.pred_card_le_card_erase (s := L ⟨k + 1, by omega⟩) (a := c' ⟨k, by omega⟩)
            omega
          obtain ⟨alt, halt⟩ := Finset.card_pos.mp (by omega : 0 < ((L ⟨k + 1, by omega⟩).erase (c' ⟨k, by omega⟩)).card)
          have halt_ne : alt ≠ c' ⟨k, by omega⟩ := (Finset.mem_erase.mp halt).1
          have halt_mem : alt ∈ L ⟨k + 1, by omega⟩ := (Finset.mem_erase.mp halt).2
          let lastCol : C := if c' ⟨k, by omega⟩ = req ⟨k + 1, by omega⟩ then alt else req ⟨k + 1, by omega⟩
          let c : Fin (k + 2) → C := fun i =>
            if h : i.1 < k + 1 then c' ⟨i.1, h⟩ else lastCol
          refine ⟨c, ?_, ?_, ?_, ?_⟩
          · intro i
            by_cases h : i.1 < k + 1
            · simp only [c, dif_pos h]; exact hc'L ⟨i.1, h⟩
            · have hi : i.1 = k + 1 := by omega
              have hfin : i = ⟨k + 1, by omega⟩ := Fin.ext hi
              rw [hfin]
              simp only [c, lt_self_iff_false, dite_false, lastCol]
              split_ifs
              · exact halt_mem
              · exact hreq ⟨k + 1, by omega⟩
          · intro i hi
            by_cases h : i + 1 < k + 1
            · have h0 : i < k + 1 := by omega
              simp only [c, dif_pos h0, dif_pos h]
              exact hc'prop i h
            · have hik : i = k := by omega
              have hfin1 : (⟨i, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ := Fin.ext hik
              have hfin2 : (⟨i + 1, hi⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hfin1, hfin2]
              simp only [c, dif_pos (by omega : k < k + 1), lt_self_iff_false, dite_false, lastCol]
              split_ifs with heq
              · exact halt_ne.symm
              · exact heq
          · intro _
            simp only [c, dif_pos (by omega : 0 < k + 1)]
            exact hc'0 (by omega)
          · intro i hi
            by_cases h : i + 1 < k + 1
            · have h0 : i < k + 1 := by omega
              simp only [c, dif_pos h0, dif_pos h]
              exact hc'req i h
            · have hik : i = k := by omega
              have hfin1 : (⟨i, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ := Fin.ext hik
              have hfin2 : (⟨i + 1, hi⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hfin1, hfin2]
              simp only [c, dif_pos (by omega : k < k + 1), lt_self_iff_false, dite_false, lastCol]
              split_ifs with heq
              · exact Or.inl heq
              · exact Or.inr rfl

-- `cycNext` and `cycPrev` are defined in `LocalListEdgeColouring.Defs`.

lemma cycNext_prev {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    cycNext hn (cycPrev hn i) = i := by
  ext; simp only [cycNext, cycPrev]
  by_cases h : i.1 = 0
  · rw [h]; simp only [Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self]
  · have h1 : i.1 + n - 1 = (i.1 - 1) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < n)]
    have h2 : i.1 - 1 + 1 = i.1 := by omega
    rw [h2, Nat.mod_eq_of_lt i.2]

lemma cycPrev_next {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    cycPrev hn (cycNext hn i) = i := by
  ext; simp only [cycNext, cycPrev]
  by_cases h : i.1 + 1 = n
  · rw [h, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    omega
  · have hlt : i.1 + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : i.1 + 1 + n - 1 = i.1 + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

/-- Retained-parity boolean on a linear walk `0, 1, ..., n-1`: retains odd positions
(0, 2, 4, ...) of each maximal run of equal requests. -/
def runRetain {n : ℕ} (req : Fin n → C) : ∀ i : ℕ, i < n → Bool
  | 0, _ => true
  | k + 1, hk =>
      if req ⟨k + 1, hk⟩ = req ⟨k, by omega⟩ then !(runRetain req k (by omega)) else true

lemma runRetain_false_prev {n : ℕ} (req : Fin n → C) (i : Fin n)
    (hf : runRetain req i.1 i.2 = false) :
    ∃ hpos : 0 < i.1,
      req i = req ⟨i.1 - 1, by omega⟩ ∧ runRetain req (i.1 - 1) (by omega) = true := by
  rcases i with ⟨ival, hival⟩
  cases ival with
  | zero =>
      simp [runRetain] at hf
  | succ k =>
      have hf' : (if req ⟨k + 1, hival⟩ = req ⟨k, by omega⟩
          then !(runRetain req k (by omega)) else true) = false := by
        simpa [runRetain] using hf
      split_ifs at hf' with heq
      refine ⟨Nat.succ_pos k, by simpa [Nat.add_sub_cancel] using heq, ?_⟩
      cases hr : runRetain req k (by omega)
      · simp [hr] at hf'
      · simpa [Nat.add_sub_cancel] using hr

lemma runRetain_adj_not_both_true_eq {n : ℕ} (req : Fin n → C) (k : ℕ) (hk : k + 1 < n)
    (heq : req ⟨k + 1, hk⟩ = req ⟨k, by omega⟩) :
    ¬ (runRetain req k (by omega) = true ∧ runRetain req (k + 1) hk = true) := by
  intro ⟨h1, h2⟩
  simp only [runRetain, heq, ↓reduceIte, h1, Bool.not_true] at h2
  exact Bool.false_ne_true h2

lemma runRetain_adj_not_both_false {n : ℕ} (req : Fin n → C) (k : ℕ) (hk : k + 1 < n) :
    ¬ (runRetain req k (by omega) = false ∧ runRetain req (k + 1) hk = false) := by
  intro ⟨h1, h2⟩
  obtain ⟨_, _, hprev⟩ := runRetain_false_prev req ⟨k + 1, hk⟩ h2
  simp only [Nat.add_sub_cancel] at hprev
  rw [h1] at hprev
  exact Bool.false_ne_true hprev

/-- Lemma 3.2 (`n:runs`) on a directed cycle of length `n ≥ 2` (even, or odd with
nonconstant requests). -/
lemma cycle_runs_exists (n : ℕ) (hn : 2 ≤ n) (L : Fin n → Finset C) (req : Fin n → C)
    (hL : ∀ i, 3 ≤ (L i).card) (hreq : ∀ i, req i ∈ L i)
    (hpar : n % 2 = 0 ∨ ∃ i j : Fin n, req i ≠ req j) :
    ∃ c : Fin n → C,
      (∀ i, c i ∈ L i) ∧
      (∀ i : Fin n, c i ≠ c (cycNext hn i)) ∧
      (∀ i : Fin n, c (cycPrev hn i) = req i ∨ c i = req i) := by
  by_cases hconst : ∀ i j : Fin n, req i = req j
  · -- Constant request `d`, so `n` must be even!
    have heven : n % 2 = 0 := by
      rcases hpar with h | ⟨i, j, hij⟩
      · exact h
      · exact absurd (hconst i j) hij
    let d : C := req ⟨0, by omega⟩
    have hd : ∀ i, req i = d := fun i => hconst i ⟨0, by omega⟩
    have halt : ∀ i : Fin n, ∃ x ∈ L i, x ≠ d := by
      intro i
      have hcard : 0 < ((L i).erase d).card := by
        have h1 := Finset.pred_card_le_card_erase (s := L i) (a := d)
        have h2 := hL i
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
      exact ⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩
    let c : Fin n → C := fun i => if i.1 % 2 = 0 then d else Classical.choose (halt i)
    refine ⟨c, ?_, ?_, ?_⟩
    · intro i
      simp only [c]
      split_ifs
      · rw [← hd i]; exact hreq i
      · exact (Classical.choose_spec (halt i)).1
    · intro i
      have hnext_par : (cycNext hn i).1 % 2 ≠ i.1 % 2 := by
        simp only [cycNext]
        by_cases hlast : i.1 + 1 = n
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < n)]; omega
      simp only [c]
      by_cases hi : i.1 % 2 = 0
      · have hni : (cycNext hn i).1 % 2 ≠ 0 := by omega
        rw [if_pos hi, if_neg hni]
        exact (Classical.choose_spec (halt (cycNext hn i))).2.symm
      · have hni : (cycNext hn i).1 % 2 = 0 := by omega
        rw [if_neg hi, if_pos hni]
        exact (Classical.choose_spec (halt i)).2
    · intro i
      rw [hd i]
      by_cases hi : i.1 % 2 = 0
      · exact Or.inr (by simp [c, hi])
      · left
        have hpi : (cycPrev hn i).1 % 2 = 0 := by
          simp only [cycPrev]
          by_cases h0 : i.1 = 0
          · omega
          · have h1 : i.1 + n - 1 = (i.1 - 1) + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < n)]
            omega
        simp [c, hpi]
  · -- Nonconstant requests: find an index `k` with `req (cycPrev hn k) ≠ req k`, then rotate!
    push_neg at hconst
    obtain ⟨i₀, j₀, hij⟩ := hconst
    have hex : ∃ k : Fin n, req (cycPrev hn k) ≠ req k := by
      by_contra hall
      push_neg at hall
      have hstep : ∀ m : ℕ, ∀ (hm : m < n), req ⟨m, hm⟩ = req ⟨0, by omega⟩ := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ t iht =>
            intro ht
            have hp : cycPrev hn ⟨t + 1, ht⟩ = ⟨t, by omega⟩ := by
              ext; simp only [cycPrev]
              have h1 : t + 1 + n - 1 = t + n := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t < n)]
            have heq := hall ⟨t + 1, ht⟩
            rw [hp] at heq
            rw [← heq, iht (by omega)]
      exact hij ((hstep i₀.1 i₀.2).trans (hstep j₀.1 j₀.2).symm)
    obtain ⟨k, hk⟩ := hex
    -- Define rotation `rot j = (k + j) % n`, with inverse `unrot i = (i + n - k) % n`.
    let rot : Fin n → Fin n := fun j => ⟨(k.1 + j.1) % n, Nat.mod_lt _ (by omega)⟩
    let unrot : Fin n → Fin n := fun i => ⟨(i.1 + n - k.1) % n, Nat.mod_lt _ (by omega)⟩
    have hrot_unrot : ∀ i, rot (unrot i) = i := by
      intro i; ext; simp only [rot, unrot]
      have h1 : k.1 + (i.1 + n - k.1) % n ≡ k.1 + (i.1 + n - k.1) [MOD n] :=
        Nat.ModEq.add_left k.1 (Nat.mod_modEq _ _)
      have h2 : k.1 + (i.1 + n - k.1) = i.1 + n := by omega
      rw [Nat.ModEq] at h1
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hunrot_rot : ∀ j, unrot (rot j) = j := by
      intro j; ext; simp only [rot, unrot]
      have h1 : (k.1 + j.1) % n + n - k.1 = ((k.1 + j.1) % n + (n - k.1)) := by omega
      rw [h1]
      have h2 : (k.1 + j.1) % n + (n - k.1) ≡ (k.1 + j.1) + (n - k.1) [MOD n] :=
        Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
      have h3 : k.1 + j.1 + (n - k.1) = j.1 + n := by omega
      rw [Nat.ModEq] at h2
      rw [h2, h3, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    have hrot_next : ∀ j, rot (cycNext hn j) = cycNext hn (rot j) := by
      intro j; ext; simp only [rot, cycNext]
      have h1 : k.1 + (j.1 + 1) % n ≡ k.1 + (j.1 + 1) [MOD n] :=
        Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
      have h2 : (k.1 + j.1) % n + 1 ≡ (k.1 + j.1) + 1 [MOD n] :=
        Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
      rw [Nat.ModEq] at h1 h2
      rw [h1, h2]; ring_nf
    have hrot_prev : ∀ j, rot (cycPrev hn j) = cycPrev hn (rot j) := by
      intro j
      have := hrot_next (cycPrev hn j)
      rw [cycNext_prev] at this
      have := congrArg (cycPrev hn) this
      simpa [cycPrev_next] using this.symm
    let L' : Fin n → Finset C := fun j => L (rot j)
    let req' : Fin n → C := fun j => req (rot j)
    have hwrap : req' ⟨n - 1, by omega⟩ ≠ req' ⟨0, by omega⟩ := by
      have hp : cycPrev hn ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
        ext; simp [cycPrev, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      have h0 : rot ⟨0, by omega⟩ = k := by
        ext; simp [rot, Nat.mod_eq_of_lt k.2]
      have hlast : rot ⟨n - 1, by omega⟩ = cycPrev hn k := by
        rw [← hp, hrot_prev, h0]
      simp only [req', h0, hlast]
      exact hk
    -- Build colouring `c'` on the rotated cycle using `runRetain req'`.
    have hskip_pick : ∀ j : Fin n, ∃ x ∈ L' j,
        x ≠ req' (cycPrev hn j) ∧ x ≠ req' (cycNext hn j) := by
      intro j
      have hcard : 0 < (((L' j).erase (req' (cycPrev hn j))).erase (req' (cycNext hn j))).card := by
        have h1 := Finset.pred_card_le_card_erase (s := L' j) (a := req' (cycPrev hn j))
        have h2 := Finset.pred_card_le_card_erase
          (s := (L' j).erase (req' (cycPrev hn j))) (a := req' (cycNext hn j))
        have h3 : 3 ≤ (L' j).card := hL (rot j)
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      exact ⟨x, hx.2.2, hx.2.1, hx.1⟩
    let c' : Fin n → C := fun j =>
      if runRetain req' j.1 j.2 then req' j else Classical.choose (hskip_pick j)
    -- Verify `c'` is valid on the rotated cycle.
    have hc'L : ∀ j, c' j ∈ L' j := by
      intro j; simp only [c']
      split_ifs
      · exact hreq (rot j)
      · exact (Classical.choose_spec (hskip_pick j)).1
    have hc'prop : ∀ j : Fin n, c' j ≠ c' (cycNext hn j) := by
      intro j
      have hret0 : runRetain req' 0 (by omega) = true := rfl
      by_cases hj : runRetain req' j.1 j.2 = true
      · by_cases hnj : runRetain req' (cycNext hn j).1 (cycNext hn j).2 = true
        · simp only [c', hj, hnj, ↓reduceIte]
          by_cases hlast : j.1 + 1 = n
          · have hj' : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hnj' : cycNext hn j = ⟨0, by omega⟩ := by
              ext; simp [cycNext, hlast]
            rw [congrArg req' hj', congrArg req' hnj']
            exact hwrap
          · have hlt : j.1 + 1 < n := by omega
            have hval : (cycNext hn j).1 = j.1 + 1 := by
              simp [cycNext, Nat.mod_eq_of_lt hlt]
            have hnj' : cycNext hn j = ⟨j.1 + 1, hlt⟩ := Fin.ext hval
            have hnj_true : runRetain req' (j.1 + 1) hlt = true := by
              have := hnj
              simp only [hval] at this
              exact this
            rw [hnj']
            intro heq
            exact runRetain_adj_not_both_true_eq req' j.1 hlt heq.symm ⟨hj, hnj_true⟩
        · have hnjf : runRetain req' (cycNext hn j).1 (cycNext hn j).2 = false := by
            cases h : runRetain req' (cycNext hn j).1 (cycNext hn j).2 <;> simp_all
          simp only [c', hj, hnjf, ↓reduceIte, Bool.false_eq_true]
          have hspec := (Classical.choose_spec (hskip_pick (cycNext hn j))).2.1
          simpa [cycPrev_next] using hspec.symm
      · have hjf : runRetain req' j.1 j.2 = false := by
          cases h : runRetain req' j.1 j.2 <;> simp_all
        have hnj : runRetain req' (cycNext hn j).1 (cycNext hn j).2 = true := by
          by_cases hlast : j.1 + 1 = n
          · have hnj' : cycNext hn j = ⟨0, by omega⟩ := by
              ext; simp [cycNext, hlast]
            simpa [hnj'] using hret0
          · have hlt : j.1 + 1 < n := by omega
            have hnj' : cycNext hn j = ⟨j.1 + 1, hlt⟩ := by
              ext; simp [cycNext, Nat.mod_eq_of_lt hlt]
            cases h : runRetain req' (cycNext hn j).1 (cycNext hn j).2
            · exfalso
              exact runRetain_adj_not_both_false req' j.1 hlt ⟨hjf, by simpa [hnj'] using h⟩
            · rfl
        simp only [c', hjf, hnj, ↓reduceIte, Bool.false_eq_true]
        exact (Classical.choose_spec (hskip_pick j)).2.2
    have hc'req : ∀ j : Fin n, c' (cycPrev hn j) = req' j ∨ c' j = req' j := by
      intro j
      by_cases hj : runRetain req' j.1 j.2 = true
      · exact Or.inr (by simp [c', hj])
      · have hjf : runRetain req' j.1 j.2 = false := by
          cases h : runRetain req' j.1 j.2 <;> simp_all
        obtain ⟨hpos, heq, hprev⟩ := runRetain_false_prev req' j hjf
        have hp : cycPrev hn j = ⟨j.1 - 1, by omega⟩ := by
          ext; simp only [cycPrev]
          have h1 : j.1 + n - 1 = (j.1 - 1) + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.1 - 1 < n)]
        left
        simp only [c', hp, hprev, ↓reduceIte]
        exact heq.symm
    -- Unrotate back to the original cycle!
    refine ⟨fun i => c' (unrot i), ?_, ?_, ?_⟩
    · intro i
      have := hc'L (unrot i)
      simpa [L', hrot_unrot] using this
    · intro i
      dsimp only
      have h1 : unrot (cycNext hn i) = cycNext hn (unrot i) := by
        apply Function.LeftInverse.injective hunrot_rot
        rw [hrot_unrot, hrot_next, hrot_unrot]
      rw [h1]
      exact hc'prop (unrot i)
    · intro i
      dsimp only
      have h1 : unrot (cycPrev hn i) = cycPrev hn (unrot i) := by
        apply Function.LeftInverse.injective hunrot_rot
        rw [hrot_unrot, hrot_prev, hrot_unrot]
      rw [h1]
      have := hc'req (unrot i)
      simpa [req', hrot_unrot] using this

end Runs

/-!
## Oriented Max-Degree-Two Subgraphs and Path/Cycle Decomposition
-/

section OrientedDecomp

variable {V E : Type*}

-- `OrientedSubgraph` is defined in `LocalListEdgeColouring.Defs`.

namespace OrientedSubgraph

variable [DecidableEq V] {G : Multigraph V E} {F : Finset E}

lemma tail_ne_head (O : OrientedSubgraph G F) {e : E} (he : e ∈ F) :
    (O.dir e).1 ≠ (O.dir e).2 :=
  G.ends_eq_pair_ne (O.ends_eq e he)

lemma tail_inc (O : OrientedSubgraph G F) {e : E} (he : e ∈ F) :
    G.Inc (O.dir e).1 e := by
  change (O.dir e).1 ∈ G.ends e
  rw [O.ends_eq e he]; simp

lemma head_inc (O : OrientedSubgraph G F) {e : E} (he : e ∈ F) :
    G.Inc (O.dir e).2 e := by
  change (O.dir e).2 ∈ G.ends e
  rw [O.ends_eq e he]; simp

lemma out_unique (O : OrientedSubgraph G F) {v : V} {e₁ e₂ : E}
    (h₁ : e₁ ∈ F) (h₂ : e₂ ∈ F) (ht₁ : (O.dir e₁).1 = v) (ht₂ : (O.dir e₂).1 = v) :
    e₁ = e₂ :=
  Finset.card_le_one.mp (O.out_le_one v) e₁ (Finset.mem_filter.mpr ⟨h₁, ht₁⟩)
    e₂ (Finset.mem_filter.mpr ⟨h₂, ht₂⟩)

lemma in_unique (O : OrientedSubgraph G F) {v : V} {e₁ e₂ : E}
    (h₁ : e₁ ∈ F) (h₂ : e₂ ∈ F) (hh₁ : (O.dir e₁).2 = v) (hh₂ : (O.dir e₂).2 = v) :
    e₁ = e₂ :=
  Finset.card_le_one.mp (O.in_le_one v) e₁ (Finset.mem_filter.mpr ⟨h₁, hh₁⟩)
    e₂ (Finset.mem_filter.mpr ⟨h₂, hh₂⟩)

lemma deg_le_two [DecidableEq E] (O : OrientedSubgraph G F) (v : V) : G.degreeIn F v ≤ 2 := by
  have hsub : G.incEdgesIn F v ⊆
      F.filter (fun e => (O.dir e).1 = v) ∪ F.filter (fun e => (O.dir e).2 = v) := by
    intro e he
    rw [Multigraph.mem_incEdgesIn] at he
    have hmem : v ∈ s((O.dir e).1, (O.dir e).2) := by
      rw [← O.ends_eq e he.1]; exact he.2
    rw [Sym2.mem_iff] at hmem
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hmem with rfl | rfl
    · exact Or.inl ⟨he.1, rfl⟩
    · exact Or.inr ⟨he.1, rfl⟩
  calc G.degreeIn F v
      ≤ (F.filter (fun e => (O.dir e).1 = v) ∪ F.filter (fun e => (O.dir e).2 = v)).card :=
        Finset.card_le_card hsub
    _ ≤ (F.filter (fun e => (O.dir e).1 = v)).card + (F.filter (fun e => (O.dir e).2 = v)).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (O.out_le_one v) (O.in_le_one v)

/-- If a vertex has degree 2 in `F`, it has a unique arriving edge and a unique departing edge. -/
lemma deg_two_exists_in_out [DecidableEq E] (O : OrientedSubgraph G F) {v : V} (hdeg : G.degreeIn F v = 2) :
    (∃ f ∈ F, (O.dir f).2 = v) ∧ (∃ e ∈ F, (O.dir e).1 = v) := by
  have hsub : G.incEdgesIn F v ⊆
      F.filter (fun e => (O.dir e).1 = v) ∪ F.filter (fun e => (O.dir e).2 = v) := by
    intro e he
    rw [Multigraph.mem_incEdgesIn] at he
    have hmem : v ∈ s((O.dir e).1, (O.dir e).2) := by
      rw [← O.ends_eq e he.1]; exact he.2
    rw [Sym2.mem_iff] at hmem
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hmem with rfl | rfl
    · exact Or.inl ⟨he.1, rfl⟩
    · exact Or.inr ⟨he.1, rfl⟩
  have hle := Finset.card_le_card hsub
  have hun := Finset.card_union_le (F.filter (fun e => (O.dir e).1 = v))
    (F.filter (fun e => (O.dir e).2 = v))
  have hout := O.out_le_one v
  have hin := O.in_le_one v
  have hout_pos : 0 < (F.filter (fun e => (O.dir e).1 = v)).card := by
    change (G.incEdgesIn F v).card = 2 at hdeg; omega
  have hin_pos : 0 < (F.filter (fun e => (O.dir e).2 = v)).card := by
    change (G.incEdgesIn F v).card = 2 at hdeg; omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hin_pos
  obtain ⟨e, he⟩ := Finset.card_pos.mp hout_pos
  exact ⟨⟨f, (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩,
         ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩⟩

end OrientedSubgraph

-- `DirectedComponent` and `DirectedComponent.RespectsOrientation` are defined in `LocalListEdgeColouring.Defs`.

/-- Every cycle component of a bipartite subgraph has even length. -/
lemma DirectedComponent.even_of_bipartite {G : Multigraph V E} {F : Finset E}
    (C : DirectedComponent G F) (hbip : G.IsBipartite F) (hcyc : C.isCycle = true) :
    C.es.length % 2 = 0 := by
  obtain ⟨col, hcol⟩ := hbip
  have hlen := C.len_spec
  simp only [hcyc, ↓reduceIte] at hlen
  have hstep : ∀ i (hi : i < C.es.length),
      col (C.vs[i]'(by omega)) ≠ col (C.vs[(i + 1) % C.es.length]'(by rw [hlen.1]; exact Nat.mod_lt _ (by omega))) := by
    intro i hi
    have hend := C.ends_spec i hi
    simp only [hcyc, ↓reduceIte] at hend
    exact hcol (C.es[i]'hi) (C.es_subset _ (List.getElem_mem hi)) _ _ hend
  have halt : ∀ i (hi : i < C.es.length),
      col (C.vs[i]'(by omega)) = if i % 2 = 0 then col (C.vs[0]'(by omega)) else !(col (C.vs[0]'(by omega))) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ k ihk =>
        intro hk
        have hs := hstep k (by omega)
        simp only [Nat.mod_eq_of_lt hk] at hs
        have hprev := ihk (by omega)
        rw [hprev] at hs
        cases hc0 : col (C.vs[0]'(by omega)) <;> cases hck : col (C.vs[k + 1]'(by omega)) <;>
          by_cases hp : k % 2 = 0 <;> simp_all <;> omega
  have hwrap := hstep (C.es.length - 1) (by omega)
  have hmod : (C.es.length - 1 + 1) % C.es.length = 0 := by
    have : C.es.length - 1 + 1 = C.es.length := by omega
    rw [this, Nat.mod_self]
  simp only [hmod] at hwrap
  have hlast := halt (C.es.length - 1) (by omega)
  rw [hlast] at hwrap
  by_contra hodd
  have hrem : (C.es.length - 1) % 2 = 0 := by omega
  simp [hrem] at hwrap

/-- Helper: walking forward in a max-degree-≤ 2 subgraph `F` until stuck or closing a cycle.
We build this inductively over remaining fuel `k`. -/
lemma walk_step_exists [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) (F : Finset E) (hdeg : ∀ v, G.degreeIn F v ≤ 2)
    (v : V) (e : E) (he : e ∈ F) (hv : G.Inc v e)
    (hdeg2 : G.degreeIn F v = 2) :
    ∃ e' ∈ F, e' ≠ e ∧ G.Inc v e' := by
  have hcard : 1 < (G.incEdgesIn F v).card := by
    unfold Multigraph.degreeIn at hdeg2; omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hcard
  rw [Multigraph.mem_incEdgesIn] at he₁ he₂
  by_cases h1 : e₁ = e
  · subst h1; exact ⟨e₂, he₂.1, hne.symm, he₂.2⟩
  · exact ⟨e₁, he₁.1, h1, he₁.2⟩

/-- Extract a single directed path or cycle component from a nonempty max-degree-≤ 2
subgraph `F`. -/
lemma exists_component_of_maxDegTwo [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) (F : Finset E) (hdeg : ∀ v, G.degreeIn F v ≤ 2)
    (hne : F.Nonempty) :
    ∃ C : DirectedComponent G F, True := by
  classical
  -- Step 1: check if there is a degree-1 vertex in `F`.
  by_cases hdeg1 : ∃ v, G.degreeIn F v = 1
  · obtain ⟨v₀, hv₀⟩ := hdeg1
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by change 0 < G.degreeIn F v₀; omega)
    rw [Multigraph.mem_incEdgesIn] at he₀
    -- Grow a maximal simple path `(vs, es)` starting from `v₀` with first edge `e₀`.
    -- State invariant: `vs` nodup, `es` nodup, `es ⊆ F`, `vs.length = es.length + 1`,
    -- `vs[0] = v₀`, `es[0] = e₀`, `ends es[i] = s(vs[i], vs[i+1])`,
    -- every internal vertex `vs[i]` (`0 < i < es.length`) has its two incident edges in `es`.
    have hgrow : ∀ fuel, ∀ (vs : List V) (es : List E),
        vs.Nodup → es.Nodup → (∀ e ∈ es, e ∈ F) →
        (hlen : vs.length = es.length + 1) → (hne_es : es ≠ []) →
        (∀ i (hi : i < es.length), G.ends (es[i]'hi) = s(vs[i]'(by omega), vs[i+1]'(by omega))) →
        (∀ e ∈ F, G.Inc (vs[0]'(by omega)) e → e ∈ es) →
        (∀ j (hj : 0 < j) (hj' : j < es.length), ∀ e ∈ F, G.Inc (vs[j]'(by omega)) e → e ∈ es) →
        F.card - es.length ≤ fuel →
        ∃ (vs' : List V) (es' : List E),
          vs'.Nodup ∧ es'.Nodup ∧ (∀ e ∈ es', e ∈ F) ∧
          (∃ (hlen' : vs'.length = es'.length + 1), es' ≠ [] ∧
          (∀ i (hi : i < es'.length), G.ends (es'[i]'hi) = s(vs'[i]'(by omega), vs'[i+1]'(by omega))) ∧
          (∀ v ∈ vs', ∀ e ∈ F, G.Inc v e → e ∈ es')) := by
      intro fuel
      induction fuel with
      | zero =>
          intro vs es hvn hen hsub hlen hne_es hends hfirst hint hfuel
          have hcard_eq : es.toFinset = F := by
            apply Finset.eq_of_subset_of_card_le
            · intro e he; exact hsub e (List.mem_toFinset.mp he)
            · rw [List.toFinset_card_of_nodup hen]; omega
          refine ⟨vs, es, hvn, hen, hsub, hlen, hne_es, hends, ?_⟩
          intro _ _ e he _
          rw [← hcard_eq, List.mem_toFinset] at he; exact he
      | succ k ihk =>
          intro vs es hvn hen hsub hlen hne_es hends hfirst hint hfuel
          let vlast := vs[es.length]'(by omega)
          let elast := es[es.length - 1]'(by have := List.length_pos_of_ne_nil hne_es; omega)
          have hlast_inc : G.Inc vlast elast := by
            have he := hends (es.length - 1) (by have := List.length_pos_of_ne_nil hne_es; omega)
            have hidx : es.length - 1 + 1 = es.length := by
              have := List.length_pos_of_ne_nil hne_es; omega
            change vlast ∈ G.ends elast
            rw [he]; simp [vlast, hidx]
          by_cases hdone : ∀ e ∈ F, G.Inc vlast e → e ∈ es
          · refine ⟨vs, es, hvn, hen, hsub, hlen, hne_es, hends, ?_⟩
            intro v hv e he hinc
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
            by_cases hj0 : j = 0
            · subst hj0; exact hfirst e he hinc
            · by_cases hjl : j = es.length
              · subst hjl; exact hdone e he hinc
              · exact hint j (by omega) (by omega) e he hinc
          · push_neg at hdone
            obtain ⟨enew, henewF, henew_inc, henew_notin⟩ := hdone
            let vnew := G.otherEnd henew_inc
            have hvnew_notin : vnew ∉ vs := by
              intro hmem
              obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
              by_cases hj0 : j = 0
              · subst hj0
                have hinc0 : G.Inc (vs[0]'(by omega)) enew := by
                  rw [hjeq]; exact G.otherEnd_inc henew_inc
                exact henew_notin (hfirst enew henewF hinc0)
              · by_cases hjl : j = es.length
                · subst hjl
                  exact G.otherEnd_ne henew_inc hjeq.symm
                · have hincj : G.Inc (vs[j]'(by omega)) enew := by
                    rw [hjeq]; exact G.otherEnd_inc henew_inc
                  exact henew_notin (hint j (by omega) (by omega) enew henewF hincj)
            have hcard_lt : es.length < F.card := by
              have hss : es.toFinset ⊂ F := by
                rw [Finset.ssubset_iff_of_subset (fun e he => hsub e (List.mem_toFinset.mp he))]
                exact ⟨enew, henewF, by rw [List.mem_toFinset]; exact henew_notin⟩
              have := Finset.card_lt_card hss
              rwa [List.toFinset_card_of_nodup hen] at this
            -- Append `vnew` and `enew`
            have hvn' : (vs ++ [vnew]).Nodup := by
              rw [List.nodup_append]; exact ⟨hvn, List.nodup_singleton _, fun x hx y hy heq => by
                simp at hy; subst hy; subst heq; exact hvnew_notin hx⟩
            have hen' : (es ++ [enew]).Nodup := by
              rw [List.nodup_append]; exact ⟨hen, List.nodup_singleton _, fun x hx y hy heq => by
                simp at hy; subst hy; subst heq; exact henew_notin hx⟩
            refine ihk (vs ++ [vnew]) (es ++ [enew]) hvn' hen' ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro e he
              simp only [List.mem_append, List.mem_singleton] at he
              rcases he with h | rfl
              · exact hsub e h
              · exact henewF
            · simp [hlen]
            · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
            · intro i hi
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hilt : i < es.length
              · rw [List.getElem_append_left hilt,
                    List.getElem_append_left (by omega),
                    List.getElem_append_left (by omega)]
                exact hends i hilt
              · have hieq : i = es.length := by omega
                subst hieq
                rw [List.getElem_append_right (le_refl _),
                    List.getElem_append_left (by omega : es.length < vs.length),
                    List.getElem_append_right (by omega : vs.length ≤ es.length + 1)]
                have hidx1 : es.length - es.length = 0 := by omega
                have hidx2 : es.length + 1 - vs.length = 0 := by omega
                simp only [hidx1, hidx2, List.getElem_singleton]
                exact (G.ends_eq_otherEnd henew_inc).symm
            · intro e he hinc
              rw [List.getElem_append_left (by omega)] at hinc
              exact List.mem_append_left _ (hfirst e he hinc)
            · intro j hj hj' e he hinc
              simp only [List.length_append, List.length_singleton] at hj'
              rw [List.getElem_append_left (by omega)] at hinc
              by_cases hjl : j < es.length
              · exact List.mem_append_left _ (hint j hj hjl e he hinc)
              · have hjeq : j = es.length := by omega
                subst hjeq
                have hcard2 : (G.incEdgesIn F vlast).card ≤ 2 := hdeg vlast
                have hmem1 : elast ∈ G.incEdgesIn F vlast :=
                  Multigraph.mem_incEdgesIn.mpr ⟨hsub _ (List.getElem_mem _), hlast_inc⟩
                have hmem2 : enew ∈ G.incEdgesIn F vlast :=
                  Multigraph.mem_incEdgesIn.mpr ⟨henewF, henew_inc⟩
                have hne12 : elast ≠ enew := fun h => henew_notin (h ▸ List.getElem_mem _)
                have hpair_sub : ({elast, enew} : Finset E) ⊆ G.incEdgesIn F vlast := by
                  intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
                have hpair_eq : ({elast, enew} : Finset E) = G.incEdgesIn F vlast := by
                  apply Finset.eq_of_subset_of_card_le hpair_sub
                  rw [Finset.card_pair hne12]; exact hcard2
                have hme : e ∈ ({elast, enew} : Finset E) := by
                  rw [hpair_eq]; exact Multigraph.mem_incEdgesIn.mpr ⟨he, hinc⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hme
                rcases hme with rfl | rfl
                · exact List.mem_append_left _ (List.getElem_mem _)
                · exact List.mem_append_right _ (List.mem_singleton_self _)
            · simp only [List.length_append, List.length_singleton]; omega
    let v₁ := G.otherEnd he₀.2
    have hvne : v₀ ≠ v₁ := (G.otherEnd_ne he₀.2).symm
    obtain ⟨vs, es, hvn, hen, hsub, hlen, hne_es, hends, hclosed⟩ :=
      hgrow F.card [v₀, v₁] [e₀]
        (by simp [hvne]) (List.nodup_singleton _)
        (fun e he => by simp at he; subst he; exact he₀.1)
        rfl (by simp)
        (fun i hi => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; simp [v₁, (G.ends_eq_otherEnd he₀.2).symm])
        (fun e he hinc => by
          have hmem : e ∈ G.incEdgesIn F v₀ := Multigraph.mem_incEdgesIn.mpr ⟨he, hinc⟩
          have hmem0 : e₀ ∈ G.incEdgesIn F v₀ := Multigraph.mem_incEdgesIn.mpr he₀
          have h1 := Finset.card_le_one.mp (by unfold Multigraph.degreeIn at hv₀; omega : (G.incEdgesIn F v₀).card ≤ 1)
          exact List.mem_singleton.mpr (h1 e hmem e₀ hmem0))
        (fun j hj hj' => by simp at hj'; omega)
        (by omega)
    exact ⟨⟨false, vs, es, hne_es, hen, hvn, hsub, by simpa using hlen,
      fun i hi => by simpa using hends i hi, hclosed⟩, trivial⟩
  · -- Case 2: Every vertex incident to `F` has degree 2 in `F`!
    push_neg at hdeg1
    have hdeg2 : ∀ v, (∃ e ∈ F, G.Inc v e) → G.degreeIn F v = 2 := by
      intro v ⟨e, he, hinc⟩
      have hpos : 0 < G.degreeIn F v :=
        Finset.card_pos.mpr ⟨e, Multigraph.mem_incEdgesIn.mpr ⟨he, hinc⟩⟩
      have hle := hdeg v
      have hne1 := hdeg1 v
      omega
    obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨v₀, v₁, hend0⟩ := G.exists_ends e₀
    have hv₀_inc : G.Inc v₀ e₀ := by change v₀ ∈ G.ends e₀; rw [hend0]; simp
    have hv₁_inc : G.Inc v₁ e₀ := by change v₁ ∈ G.ends e₀; rw [hend0]; simp
    have hvne : v₀ ≠ v₁ := G.ends_eq_pair_ne hend0
    -- Grow a simple path `(vs, es)` starting from `v₀, v₁` with `e₀` until the next edge
    -- from `vlast` goes back to `v₀` (it CANNOT hit any intermediate vertex since their
    -- two edges are already in `es`!).
    have hgrow : ∀ fuel, ∀ (vs : List V) (es : List E),
        vs.Nodup → es.Nodup → (∀ e ∈ es, e ∈ F) →
        (hlen : vs.length = es.length + 1) → (hne_es : es ≠ []) →
        (∀ i (hi : i < es.length), G.ends (es[i]'hi) = s(vs[i]'(by omega), vs[i+1]'(by omega))) →
        (∀ j (hj : 0 < j) (hj' : j < es.length), ∀ e ∈ F, G.Inc (vs[j]'(by omega)) e → e ∈ es) →
        F.card - es.length ≤ fuel →
        ∃ C : DirectedComponent G F, True := by
      intro fuel
      induction fuel with
      | zero =>
          intro vs es hvn hen hsub hlen hne_es hends hint hfuel
          -- Impossible for a 2-regular nonempty subgraph to be an open path of all edges,
          -- because `vs[0]` has degree 2 in `F` so it must have another edge `e' ∈ F \ {es[0]}`
          -- which by `es.toFinset = F` must be in `es`, hence some `es[i]` (`i ≥ 1`), forcing
          -- `vs[0]` to be an endpoint of `es[i]` -> impossible unless `i = es.length - 1` and `vs[es.length] = vs[0]`!
          have hcard_eq : es.toFinset = F := by
            apply Finset.eq_of_subset_of_card_le
            · intro e he; exact hsub e (List.mem_toFinset.mp he)
            · rw [List.toFinset_card_of_nodup hen]; omega
          have h0_inc : G.Inc (vs[0]'(by omega)) (es[0]'(List.length_pos_of_ne_nil hne_es)) := by
            change vs[0]'(by omega) ∈ G.ends (es[0]'_)
            rw [hends 0 (List.length_pos_of_ne_nil hne_es)]; simp
          have h0_deg2 := hdeg2 (vs[0]'(by omega)) ⟨es[0]'_, hsub _ (List.getElem_mem _), h0_inc⟩
          obtain ⟨e', he'F, he'ne, he'inc⟩ := walk_step_exists G F hdeg (vs[0]'(by omega))
            (es[0]'_) (hsub _ (List.getElem_mem _)) h0_inc h0_deg2
          have he'in : e' ∈ es := by rw [← List.mem_toFinset, hcard_eq]; exact he'F
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he'in
          have hidx_pos : 0 < idx := by
            by_contra h0; push_neg at h0
            have : idx = 0 := by omega
            subst this; exact he'ne rfl
          have hend_idx := hends idx hidx
          have hmem_idx : vs[0]'(by omega) ∈ s(vs[idx]'(by omega), vs[idx + 1]'(by omega)) := by
            rw [← hend_idx]; exact he'inc
          rw [Sym2.mem_iff] at hmem_idx
          rcases hmem_idx with h | h
          · have := (List.nodup_iff_injective_getElem.mp hvn) (a₁ := ⟨0, by omega⟩) (a₂ := ⟨idx, by omega⟩) h
            simp at this; omega
          · have := (List.nodup_iff_injective_getElem.mp hvn) (a₁ := ⟨0, by omega⟩) (a₂ := ⟨idx + 1, by omega⟩) h
            simp at this
      | succ k ihk =>
          intro vs es hvn hen hsub hlen hne_es hends hint hfuel
          let vlast := vs[es.length]'(by omega)
          let elast := es[es.length - 1]'(by have := List.length_pos_of_ne_nil hne_es; omega)
          have hlast_inc : G.Inc vlast elast := by
            have he := hends (es.length - 1) (by have := List.length_pos_of_ne_nil hne_es; omega)
            have hidx : es.length - 1 + 1 = es.length := by
              have := List.length_pos_of_ne_nil hne_es; omega
            change vlast ∈ G.ends elast
            rw [he]; simp [vlast, hidx]
          have hlast_deg2 := hdeg2 vlast ⟨elast, hsub _ (List.getElem_mem _), hlast_inc⟩
          obtain ⟨enew, henewF, henew_ne, henew_inc⟩ :=
            walk_step_exists G F hdeg vlast elast (hsub _ (List.getElem_mem _)) hlast_inc hlast_deg2
          have henew_notin : enew ∉ es := by
            intro hmem
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
            have hne_last : idx ≠ es.length - 1 := by
              intro h; subst h; exact henew_ne rfl
            have hmem_idx : vlast ∈ s(vs[idx]'(by omega), vs[idx + 1]'(by omega)) := by
              rw [← hends idx hidx]; exact henew_inc
            rw [Sym2.mem_iff] at hmem_idx
            rcases hmem_idx with h | h
            · have := (List.nodup_iff_injective_getElem.mp hvn) (a₁ := ⟨es.length, by omega⟩) (a₂ := ⟨idx, by omega⟩) h
              simp at this; omega
            · have := (List.nodup_iff_injective_getElem.mp hvn) (a₁ := ⟨es.length, by omega⟩) (a₂ := ⟨idx + 1, by omega⟩) h
              simp at this; omega
          let vnew := G.otherEnd henew_inc
          by_cases hvnew0 : vnew = vs[0]'(by omega)
          · -- We closed a cycle! `vs` (length `es.length + 1 ≥ 2`) and `es ++ [enew]` (length `es.length + 1 ≥ 2`)!
            have hen' : (es ++ [enew]).Nodup := by
              rw [List.nodup_append]; exact ⟨hen, List.nodup_singleton _, fun x hx y hy heq => by
                simp at hy; subst hy; subst heq; exact henew_notin hx⟩
            refine ⟨⟨true, vs, es ++ [enew], by simp, hen', hvn, ?_, ?_, ?_, ?_⟩, trivial⟩
            · intro e he; simp only [List.mem_append, List.mem_singleton] at he
              rcases he with h | rfl
              · exact hsub e h
              · exact henewF
            · simp only [↓reduceIte, List.length_append, List.length_singleton]
              have := List.length_pos_of_ne_nil hne_es
              exact ⟨hlen, by omega⟩
            · intro i hi
              simp only [↓reduceIte, List.length_append, List.length_singleton] at hi ⊢
              by_cases hilt : i < es.length
              · have hmod : (i + 1) % (es.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
                simp only [hmod]
                rw [List.getElem_append_left hilt]
                exact hends i hilt
              · have hieq : i = es.length := by omega
                subst hieq
                have hmod : (es.length + 1) % (es.length + 1) = 0 := Nat.mod_self _
                simp only [hmod]
                rw [List.getElem_append_right (le_refl _)]
                simp only [Nat.sub_self, List.getElem_singleton]
                rw [← hvnew0]
                exact (G.ends_eq_otherEnd henew_inc).symm
            · intro v hv e he hinc
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
              by_cases hj0 : j = 0
              · subst hj0
                -- `vs[0]` has `es[0]` and `enew` as two distinct incident edges in `F`!
                have he0_inc : G.Inc (vs[0]'(by omega)) (es[0]'(List.length_pos_of_ne_nil hne_es)) := by
                  change vs[0]'(by omega) ∈ G.ends (es[0]'_)
                  rw [hends 0 (List.length_pos_of_ne_nil hne_es)]; simp
                have hen_inc0 : G.Inc (vs[0]'(by omega)) enew := by
                  rw [← hvnew0]; exact G.otherEnd_inc henew_inc
                have hne0 : (es[0]'(List.length_pos_of_ne_nil hne_es)) ≠ enew :=
                  fun h => henew_notin (h ▸ List.getElem_mem _)
                have hpair_sub : ({es[0]'(List.length_pos_of_ne_nil hne_es), enew} : Finset E) ⊆
                    G.incEdgesIn F (vs[0]'(by omega)) := by
                  intro x hx; simp at hx; rcases hx with rfl | rfl
                  · exact Multigraph.mem_incEdgesIn.mpr ⟨hsub _ (List.getElem_mem _), he0_inc⟩
                  · exact Multigraph.mem_incEdgesIn.mpr ⟨henewF, hen_inc0⟩
                have hpair_eq : ({es[0]'(List.length_pos_of_ne_nil hne_es), enew} : Finset E) =
                    G.incEdgesIn F (vs[0]'(by omega)) := by
                  apply Finset.eq_of_subset_of_card_le hpair_sub
                  rw [Finset.card_pair hne0]; exact hdeg _
                have hme : e ∈ ({es[0]'(List.length_pos_of_ne_nil hne_es), enew} : Finset E) := by
                  rw [hpair_eq]; exact Multigraph.mem_incEdgesIn.mpr ⟨he, hinc⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hme
                rcases hme with rfl | rfl
                · exact List.mem_append_left _ (List.getElem_mem _)
                · exact List.mem_append_right _ (List.mem_singleton_self _)
              · by_cases hjl : j = es.length
                · subst hjl
                  have hpair_sub : ({elast, enew} : Finset E) ⊆ G.incEdgesIn F vlast := by
                    intro x hx; simp at hx; rcases hx with rfl | rfl
                    · exact Multigraph.mem_incEdgesIn.mpr ⟨hsub _ (List.getElem_mem _), hlast_inc⟩
                    · exact Multigraph.mem_incEdgesIn.mpr ⟨henewF, henew_inc⟩
                  have hpair_eq : ({elast, enew} : Finset E) = G.incEdgesIn F vlast := by
                    apply Finset.eq_of_subset_of_card_le hpair_sub
                    rw [Finset.card_pair henew_ne.symm]; exact hdeg _
                  have hme : e ∈ ({elast, enew} : Finset E) := by
                    rw [hpair_eq]; exact Multigraph.mem_incEdgesIn.mpr ⟨he, hinc⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hme
                  rcases hme with rfl | rfl
                  · exact List.mem_append_left _ (List.getElem_mem _)
                  · exact List.mem_append_right _ (List.mem_singleton_self _)
                · exact List.mem_append_left _ (hint j (by omega) (by omega) e he hinc)
          · -- `vnew` is NOT in `vs`: append and continue!
            have hvnew_notin : vnew ∉ vs := by
              intro hmem
              obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
              by_cases hj0 : j = 0
              · subst hj0; exact hvnew0 hjeq.symm
              · by_cases hjl : j = es.length
                · subst hjl; exact G.otherEnd_ne henew_inc hjeq.symm
                · have hincj : G.Inc (vs[j]'(by omega)) enew := by
                    rw [hjeq]; exact G.otherEnd_inc henew_inc
                  exact henew_notin (hint j (by omega) (by omega) enew henewF hincj)
            have hcard_lt : es.length < F.card := by
              have hss : es.toFinset ⊂ F := by
                rw [Finset.ssubset_iff_of_subset (fun e he => hsub e (List.mem_toFinset.mp he))]
                exact ⟨enew, henewF, by rw [List.mem_toFinset]; exact henew_notin⟩
              have := Finset.card_lt_card hss
              rwa [List.toFinset_card_of_nodup hen] at this
            have hvn' : (vs ++ [vnew]).Nodup := by
              rw [List.nodup_append]; exact ⟨hvn, List.nodup_singleton _, fun x hx y hy heq => by
                simp at hy; subst hy; subst heq; exact hvnew_notin hx⟩
            have hen' : (es ++ [enew]).Nodup := by
              rw [List.nodup_append]; exact ⟨hen, List.nodup_singleton _, fun x hx y hy heq => by
                simp at hy; subst hy; subst heq; exact henew_notin hx⟩
            refine ihk (vs ++ [vnew]) (es ++ [enew]) hvn' hen' ?_ ?_ ?_ ?_ ?_ ?_
            · intro e he; simp only [List.mem_append, List.mem_singleton] at he
              rcases he with h | rfl
              · exact hsub e h
              · exact henewF
            · simp [hlen]
            · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
            · intro i hi
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hilt : i < es.length
              · rw [List.getElem_append_left hilt,
                    List.getElem_append_left (by omega),
                    List.getElem_append_left (by omega)]
                exact hends i hilt
              · have hieq : i = es.length := by omega
                subst hieq
                rw [List.getElem_append_right (le_refl _),
                    List.getElem_append_left (by omega : es.length < vs.length),
                    List.getElem_append_right (by omega : vs.length ≤ es.length + 1)]
                have hidx1 : es.length - es.length = 0 := by omega
                have hidx2 : es.length + 1 - vs.length = 0 := by omega
                simp only [hidx1, hidx2, List.getElem_singleton]
                exact (G.ends_eq_otherEnd henew_inc).symm
            · intro j hj hj' e he hinc
              simp only [List.length_append, List.length_singleton] at hj'
              rw [List.getElem_append_left (by omega)] at hinc
              by_cases hjl : j < es.length
              · exact List.mem_append_left _ (hint j hj hjl e he hinc)
              · have hjeq : j = es.length := by omega
                subst hjeq
                have hpair_sub : ({elast, enew} : Finset E) ⊆ G.incEdgesIn F vlast := by
                  intro x hx; simp at hx; rcases hx with rfl | rfl
                  · exact Multigraph.mem_incEdgesIn.mpr ⟨hsub _ (List.getElem_mem _), hlast_inc⟩
                  · exact Multigraph.mem_incEdgesIn.mpr ⟨henewF, henew_inc⟩
                have hpair_eq : ({elast, enew} : Finset E) = G.incEdgesIn F vlast := by
                  apply Finset.eq_of_subset_of_card_le hpair_sub
                  rw [Finset.card_pair henew_ne.symm]; exact hdeg _
                have hme : e ∈ ({elast, enew} : Finset E) := by
                  rw [hpair_eq]; exact Multigraph.mem_incEdgesIn.mpr ⟨he, hinc⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hme
                rcases hme with rfl | rfl
                · exact List.mem_append_left _ (List.getElem_mem _)
                · exact List.mem_append_right _ (List.mem_singleton_self _)
            · simp only [List.length_append, List.length_singleton]; omega
    exact hgrow F.card [v₀, v₁] [e₀]
      (by simp [hvne]) (List.nodup_singleton _)
      (fun e he => by simp at he; subst he; exact he₀)
      rfl (by simp)
      (fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simpa using hend0)
      (fun j hj hj' => by simp at hj'; omega)
      (by omega)

/-- Lifting a component of `F \ S` back to `F` when `S` is vertex-disjoint from `F \ S`. -/
def DirectedComponent.liftSubset {G : Multigraph V E} {F₁ F₂ : Finset E}
    (C : DirectedComponent G F₁) (hsub : F₁ ⊆ F₂)
    (hclosed : ∀ v ∈ C.vs, ∀ e ∈ F₂, G.Inc v e → e ∈ F₁) :
    DirectedComponent G F₂ where
  isCycle := C.isCycle
  vs := C.vs
  es := C.es
  es_ne_nil := C.es_ne_nil
  es_nodup := C.es_nodup
  vs_nodup := C.vs_nodup
  es_subset := fun e he => hsub (C.es_subset e he)
  len_spec := C.len_spec
  ends_spec := C.ends_spec
  closed_in_F := fun v hv e he hinc => C.closed_in_F v hv e (hclosed v hv e he hinc) hinc

/-- Full decomposition of any max-degree-≤ 2 subgraph `F` into pairwise vertex-disjoint
(hence edge-disjoint) directed path and cycle components covering all edges of `F`. -/
lemma maxDegTwo_decomp [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) (F : Finset E) (hdeg : ∀ v, G.degreeIn F v ≤ 2) :
    ∃ cs : List (DirectedComponent G F),
      (∀ e ∈ F, ∃ C ∈ cs, e ∈ C.es) ∧
      (∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
        ∀ v, v ∈ (cs[i]'hi).vs → v ∉ (cs[j]'hj).vs) := by
  classical
  -- Strong induction on `F.card`.
  have hmain : ∀ n, ∀ F : Finset E, F.card ≤ n → (∀ v, G.degreeIn F v ≤ 2) →
      ∃ cs : List (DirectedComponent G F),
        (∀ e ∈ F, ∃ C ∈ cs, e ∈ C.es) ∧
        (∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
          ∀ v, v ∈ (cs[i]'hi).vs → v ∉ (cs[j]'hj).vs) := by
    intro n
    induction n with
    | zero =>
        intro F hF _
        have hmt : F = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hmt
        exact ⟨[], fun _ h => by simp at h, fun _ _ hi => by simp at hi⟩
    | succ k ih =>
        intro F hF hdegF
        by_cases hmt : F = ∅
        · subst hmt
          exact ⟨[], fun _ h => by simp at h, fun _ _ hi => by simp at hi⟩
        · obtain ⟨C, _⟩ := exists_component_of_maxDegTwo G F hdegF (Finset.nonempty_iff_ne_empty.mpr hmt)
          let F' := F \ C.es.toFinset
          have hsubF' : F' ⊆ F := Finset.sdiff_subset
          have hlt : F'.card < F.card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset hsubF']
            obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil C.es C.es_ne_nil
            exact ⟨e₀, C.es_subset e₀ he₀, by simp [F', he₀]⟩
          have hdegF' : ∀ v, G.degreeIn F' v ≤ 2 := fun v =>
            le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsubF')) (hdegF v)
          obtain ⟨cs', hcov', hdisj'⟩ := ih F' (by omega) hdegF'
          have hclosed' : ∀ D ∈ cs', ∀ v ∈ D.vs, ∀ e ∈ F, G.Inc v e → e ∈ F' := by
            intro D hD v hv e he hinc
            rw [Finset.mem_sdiff]
            refine ⟨he, ?_⟩
            intro heC
            rw [List.mem_toFinset] at heC
            -- If `e ∈ C.es` and `G.Inc v e`, then `v ∈ C.vs`!
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem heC
            have hend := C.ends_spec idx hidx
            have hvC : v ∈ C.vs := by
              have hmem : v ∈ G.ends (C.es[idx]'hidx) := hinc
              rw [hend, Sym2.mem_iff] at hmem
              rcases hmem with rfl | rfl <;> exact List.getElem_mem _
            -- Now `v ∈ D.vs` means `D` has an edge `eD ∈ D.es ⊆ F'` incident to `v`!
            have hexD : ∃ eD ∈ D.es, G.Inc v eD := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
              have hlenD := D.len_spec
              cases hcycD : D.isCycle
              · simp only [hcycD, Bool.false_eq_true, ↓reduceIte] at hlenD
                by_cases hjlt : j < D.es.length
                · refine ⟨D.es[j]'hjlt, List.getElem_mem _, ?_⟩
                  have h := D.ends_spec j hjlt
                  simp only [hcycD, Bool.false_eq_true, ↓reduceIte] at h
                  change D.vs[j]'hj ∈ G.ends (D.es[j]'hjlt)
                  rw [h]; simp
                · have hjeq : j = D.es.length := by omega
                  have hpos := List.length_pos_of_ne_nil D.es_ne_nil
                  refine ⟨D.es[D.es.length - 1]'(by omega), List.getElem_mem _, ?_⟩
                  have h := D.ends_spec (D.es.length - 1) (by omega)
                  simp only [hcycD, Bool.false_eq_true, ↓reduceIte] at h
                  have hidx' : D.es.length - 1 + 1 = j := by omega
                  change D.vs[j]'hj ∈ G.ends _
                  rw [h]; simp [hidx']
              · simp only [hcycD, ↓reduceIte] at hlenD
                have hjlt : j < D.es.length := by omega
                refine ⟨D.es[j]'hjlt, List.getElem_mem _, ?_⟩
                have h := D.ends_spec j hjlt
                simp only [hcycD, ↓reduceIte] at h
                change D.vs[j]'hj ∈ G.ends (D.es[j]'hjlt)
                rw [h]; simp
            obtain ⟨eD, heD, hincD⟩ := hexD
            have heDF' : eD ∈ F' := D.es_subset eD heD
            have heDC : eD ∈ C.es := C.closed_in_F v hvC eD (hsubF' heDF') hincD
            exact (Finset.mem_sdiff.mp heDF').2 (List.mem_toFinset.mpr heDC)
          let csLifted : List (DirectedComponent G F) :=
            cs'.pmap (fun D hD => D.liftSubset hsubF' (hclosed' D hD)) (fun _ h => h)
          refine ⟨C :: csLifted, ?_, ?_⟩
          · intro e he
            by_cases heC : e ∈ C.es
            · exact ⟨C, List.mem_cons_self, heC⟩
            · have heF' : e ∈ F' := Finset.mem_sdiff.mpr ⟨he, by rw [List.mem_toFinset]; exact heC⟩
              obtain ⟨D, hD, heD⟩ := hcov' e heF'
              refine ⟨D.liftSubset hsubF' (hclosed' D hD),
                List.mem_cons_of_mem _ (List.mem_pmap.mpr ⟨D, hD, rfl⟩), heD⟩
          · intro i j hi hj hij v hv
            have hex_of_mem : ∀ (D : DirectedComponent G F'), v ∈ D.vs → ∃ eD ∈ D.es, G.Inc v eD := by
              intro D hvD
              obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hvD
              have hlenD := D.len_spec
              cases hcycD : D.isCycle
              · simp only [hcycD, Bool.false_eq_true, ↓reduceIte] at hlenD
                by_cases hmlt : m < D.es.length
                · refine ⟨D.es[m]'hmlt, List.getElem_mem _, ?_⟩
                  have h := D.ends_spec m hmlt
                  simp only [hcycD, Bool.false_eq_true, ↓reduceIte] at h
                  change D.vs[m]'hm ∈ G.ends (D.es[m]'hmlt)
                  rw [h]; exact Sym2.mem_iff.mpr (Or.inl rfl)
                · have hmeq : m = D.es.length := by omega
                  have hpos := List.length_pos_of_ne_nil D.es_ne_nil
                  refine ⟨D.es[D.es.length - 1]'(by omega), List.getElem_mem _, ?_⟩
                  have h := D.ends_spec (D.es.length - 1) (by omega)
                  simp only [hcycD, Bool.false_eq_true, ↓reduceIte] at h
                  change D.vs[m]'hm ∈ G.ends _
                  rw [h]; refine Sym2.mem_iff.mpr (Or.inr ?_); congr 1; omega
              · simp only [hcycD, ↓reduceIte] at hlenD
                have hmlt : m < D.es.length := by omega
                refine ⟨D.es[m]'hmlt, List.getElem_mem _, ?_⟩
                have h := D.ends_spec m hmlt
                simp only [hcycD, ↓reduceIte] at h
                change D.vs[m]'hm ∈ G.ends (D.es[m]'hmlt)
                rw [h]; exact Sym2.mem_iff.mpr (Or.inl rfl)
            cases i with
            | zero =>
                cases j with
                | zero => exact absurd rfl hij
                | succ j' =>
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ, csLifted,
                      List.getElem_pmap] at hv ⊢
                    intro hvD
                    let D := cs'[j']'(by simp [csLifted] at hj; omega)
                    obtain ⟨eD, heD, hincD⟩ := hex_of_mem D hvD
                    have heDF' : eD ∈ F' := D.es_subset eD heD
                    have heDC : eD ∈ C.es := C.closed_in_F v hv eD (hsubF' heDF') hincD
                    exact (Finset.mem_sdiff.mp heDF').2 (List.mem_toFinset.mpr heDC)
            | succ i' =>
                cases j with
                | zero =>
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ, csLifted,
                      List.getElem_pmap] at hv ⊢
                    intro hvC
                    let D := cs'[i']'(by simp [csLifted] at hi; omega)
                    obtain ⟨eD, heD, hincD⟩ := hex_of_mem D hv
                    have heDF' : eD ∈ F' := D.es_subset eD heD
                    have heDC : eD ∈ C.es := C.closed_in_F v hvC eD (hsubF' heDF') hincD
                    exact (Finset.mem_sdiff.mp heDF').2 (List.mem_toFinset.mpr heDC)
                | succ j' =>
                    simp only [List.getElem_cons_succ, csLifted, List.getElem_pmap] at hv ⊢
                    exact hdisj' i' j' (by simp [csLifted] at hi; omega)
                      (by simp [csLifted] at hj; omega) (by omega) v hv
  exact hmain F.card F (le_refl _) hdeg

/-- Helper: vertex list for a reversed cycle `v_0, v_{m-1}, v_{m-2}, ..., v_1`. -/
def revCycleVs {V : Type*} (vs : List V) : List V :=
  List.ofFn (fun i : Fin vs.length => vs[(vs.length - i.1) % vs.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)))

lemma revCycleVs_length {V : Type*} (vs : List V) : (revCycleVs vs).length = vs.length := by
  simp [revCycleVs]

lemma revCycleVs_mem {V : Type*} {vs : List V} {v : V} (hv : v ∈ revCycleVs vs) : v ∈ vs := by
  simp only [revCycleVs, List.mem_ofFn] at hv
  obtain ⟨i, rfl⟩ := hv
  exact List.getElem_mem _

lemma revCycleVs_nodup {V : Type*} {vs : List V} (hnd : vs.Nodup) : (revCycleVs vs).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  simp only [revCycleVs, List.getElem_ofFn] at hij
  have hi : i.1 < vs.length := by simpa [revCycleVs] using i.2
  have hj : j.1 < vs.length := by simpa [revCycleVs] using j.2
  have hpos : 0 < vs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have hinj := (List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨(vs.length - i.1) % vs.length, Nat.mod_lt _ hpos⟩)
    (a₂ := ⟨(vs.length - j.1) % vs.length, Nat.mod_lt _ hpos⟩) hij
  simp only [Fin.mk.injEq] at hinj
  ext
  by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
  · omega
  · rw [hi0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : vs.length - j.1 < vs.length)] at hinj
    omega
  · rw [hj0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : vs.length - i.1 < vs.length)] at hinj
    omega
  · rw [Nat.mod_eq_of_lt (by omega : vs.length - i.1 < vs.length),
        Nat.mod_eq_of_lt (by omega : vs.length - j.1 < vs.length)] at hinj
    omega

/-- Reverse a `DirectedComponent` (flipping the traversal direction of a path or cycle). -/
def DirectedComponent.reverse {G : Multigraph V E} {F : Finset E}
    (C : DirectedComponent G F) : DirectedComponent G F where
  isCycle := C.isCycle
  vs := if C.isCycle then revCycleVs C.vs else C.vs.reverse
  es := C.es.reverse
  es_ne_nil := List.reverse_ne_nil_iff.mpr C.es_ne_nil
  es_nodup := List.nodup_reverse.mpr C.es_nodup
  vs_nodup := by
    cases hcyc : C.isCycle
    · simpa [hcyc] using List.nodup_reverse.mpr C.vs_nodup
    · simpa [hcyc] using revCycleVs_nodup C.vs_nodup
  es_subset := fun e he => C.es_subset e (List.mem_reverse.mp he)
  len_spec := by
    cases hcyc : C.isCycle
    · have hlen := C.len_spec; simp [hcyc] at hlen ⊢; exact hlen
    · have hlen := C.len_spec; simp [hcyc] at hlen ⊢; exact ⟨by rw [revCycleVs_length]; exact hlen.1, hlen.2⟩
  ends_spec := by
    intro i hi
    simp only [List.length_reverse] at hi ⊢
    by_cases hcyc : C.isCycle = true
    · simp only [hcyc, ↓reduceIte]
      have hlen := C.len_spec; simp only [hcyc, ↓reduceIte] at hlen
      rw [List.getElem_reverse]
      simp only [revCycleVs, List.getElem_ofFn]
      have hidx : C.es.length - 1 - i < C.es.length := by omega
      have hend := C.ends_spec (C.es.length - 1 - i) hidx
      simp only [hcyc, ↓reduceIte] at hend
      rw [hend, Sym2.eq_swap, Sym2.eq_iff]
      left
      refine ⟨?_, ?_⟩
      · congr 1
        rw [hlen.1]; congr 1; omega
      · congr 1
        rw [hlen.1]
        by_cases hlast : i + 1 = C.es.length
        · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega : i + 1 < C.es.length)]
          rw [Nat.mod_eq_of_lt (by omega : C.es.length - (i + 1) < C.es.length)]
          omega
    · have hcycf : C.isCycle = false := by cases h : C.isCycle <;> simp_all
      simp only [hcycf, Bool.false_eq_true, ↓reduceIte]
      have hlen := C.len_spec; simp only [hcycf, Bool.false_eq_true, ↓reduceIte] at hlen
      rw [List.getElem_reverse, List.getElem_reverse, List.getElem_reverse]
      have hidx : C.es.length - 1 - i < C.es.length := by omega
      have hend := C.ends_spec (C.es.length - 1 - i) hidx
      simp only [hcycf, Bool.false_eq_true, ↓reduceIte] at hend
      rw [hend, Sym2.eq_swap]
      congr 1 <;> congr 1 <;> omega
  closed_in_F := by
    intro v hv
    cases hcyc : C.isCycle
    · simp only [hcyc, Bool.false_eq_true, ↓reduceIte] at hv
      intro e he hinc
      exact List.mem_reverse.mpr (C.closed_in_F v (List.mem_reverse.mp hv) e he hinc)
    · simp only [hcyc, ↓reduceIte] at hv
      intro e he hinc
      exact List.mem_reverse.mpr (C.closed_in_F v (revCycleVs_mem hv) e he hinc)

/-- Every `DirectedComponent` of `F` agrees with a given `OrientedSubgraph G F` either
in its current direction or in its reverse direction. -/
lemma DirectedComponent.respects_or_reverse [DecidableEq V] {G : Multigraph V E} {F : Finset E}
    (O : OrientedSubgraph G F) (C : DirectedComponent G F) :
    C.RespectsOrientation O ∨ C.reverse.RespectsOrientation O := by
  -- Helper: if edge 0 respects `O`, then all edges respect `O`.
  have hprop : ∀ D : DirectedComponent G F,
      (let h0 := List.length_pos_of_ne_nil D.es_ne_nil
       O.dir (D.es[0]'h0) = (D.vs[0]'(by cases hc : D.isCycle <;> have := D.len_spec <;> simp [hc] at this ⊢ <;> omega),
         D.vs[if D.isCycle then 1 % D.es.length else 1]'(by
           cases hc : D.isCycle <;> have := D.len_spec <;> simp [hc] at this ⊢
           · omega
           · rw [this.1]; exact Nat.mod_lt _ (by omega)))) →
      D.RespectsOrientation O := by
    intro D h0 i hi
    induction i with
    | zero => exact h0
    | succ k ihk =>
        have hk : k < D.es.length := by omega
        have hprev := ihk hk
        have hlen := D.len_spec
        -- `D.es[k]` arrives at `u = D.vs[k+1]`, and `D.es[k+1] ≠ D.es[k]` is also incident to `u`.
        have hne_e : D.es[k + 1]'hi ≠ D.es[k]'hk := by
          intro heq
          have hinj := (List.nodup_iff_injective_getElem.mp D.es_nodup) (a₁ := ⟨k + 1, hi⟩) (a₂ := ⟨k, hk⟩) heq
          simp at hinj
        have hidx_k : (if D.isCycle then (k + 1) % D.es.length else k + 1) = k + 1 := by
          cases hc : D.isCycle
          · simp
          · simp [Nat.mod_eq_of_lt hi]
        have hprev_head : (O.dir (D.es[k]'hk)).2 =
            D.vs[k + 1]'(by cases hc : D.isCycle <;> simp [hc] at hlen ⊢ <;> omega) := by
          have := congrArg Prod.snd hprev
          simpa [hidx_k] using this
        have hend_next := D.ends_spec (k + 1) hi
        have ho_next := O.ends_eq (D.es[k + 1]'hi) (D.es_subset _ (List.getElem_mem hi))
        have hsym : s((O.dir (D.es[k + 1]'hi)).1, (O.dir (D.es[k + 1]'hi)).2) =
            s(D.vs[k + 1]'(by cases hc : D.isCycle <;> simp [hc] at hlen ⊢ <;> omega),
              D.vs[if D.isCycle then (k + 1 + 1) % D.es.length else k + 1 + 1]'(by
                cases hc : D.isCycle <;> simp [hc] at hlen ⊢
                · omega
                · rw [hlen.1]; exact Nat.mod_lt _ (by omega))) := by
          rw [← ho_next, hend_next]
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso
          exact hne_e (O.in_unique (D.es_subset _ (List.getElem_mem hi))
            (D.es_subset _ (List.getElem_mem hk)) h2 hprev_head)
  have h0 := List.length_pos_of_ne_nil C.es_ne_nil
  have hend0 := C.ends_spec 0 h0
  have ho0 := O.ends_eq (C.es[0]'h0) (C.es_subset _ (List.getElem_mem h0))
  have hsym : s((O.dir (C.es[0]'h0)).1, (O.dir (C.es[0]'h0)).2) =
      s(C.vs[0]'(by cases hc : C.isCycle <;> have := C.len_spec <;> simp [hc] at this ⊢ <;> omega),
        C.vs[if C.isCycle then (0 + 1) % C.es.length else 0 + 1]'(by
          cases hc : C.isCycle <;> have := C.len_spec <;> simp [hc] at this ⊢
          · omega
          · rw [this.1]; exact Nat.mod_lt _ (by omega))) := by
    rw [← ho0, hend0]
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (hprop C (by simpa using Prod.ext h1 h2))
  · right
    have h0r := List.length_pos_of_ne_nil C.reverse.es_ne_nil
    have hend0r := C.reverse.ends_spec 0 h0r
    have ho0r := O.ends_eq (C.reverse.es[0]'h0r) (C.reverse.es_subset _ (List.getElem_mem h0r))
    have hsymr : s((O.dir (C.reverse.es[0]'h0r)).1, (O.dir (C.reverse.es[0]'h0r)).2) =
        s(C.reverse.vs[0]'(by cases hc : C.reverse.isCycle <;> have := C.reverse.len_spec <;> simp [hc] at this ⊢ <;> omega),
          C.reverse.vs[if C.reverse.isCycle then (0 + 1) % C.reverse.es.length else 0 + 1]'(by
            cases hc : C.reverse.isCycle <;> have := C.reverse.len_spec <;> simp [hc] at this ⊢
            · omega
            · rw [this.1]; exact Nat.mod_lt _ (by omega))) := by
      rw [← ho0r, hend0r]
    rw [Sym2.eq_iff] at hsymr
    rcases hsymr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
    · exact hprop C.reverse (by simpa using Prod.ext hr1 hr2)
    · exfalso
      have hback : ∀ i (hi : i < C.reverse.es.length),
          O.dir (C.reverse.es[i]'hi) =
            (C.reverse.vs[if C.reverse.isCycle then (i + 1) % C.reverse.es.length else i + 1]'(by
              cases hc : C.reverse.isCycle <;> have := C.reverse.len_spec <;> simp [hc] at this ⊢
              · omega
              · rw [this.1]; exact Nat.mod_lt _ (by omega)),
             C.reverse.vs[i]'(by cases hc : C.reverse.isCycle <;> have := C.reverse.len_spec <;> simp [hc] at this ⊢ <;> omega)) := by
        intro i hi
        induction i with
        | zero => simpa using Prod.ext hr1 hr2
        | succ k ihk =>
            have hk : k < C.reverse.es.length := by omega
            have hprev := ihk hk
            have hlen := C.reverse.len_spec
            have hne_e : C.reverse.es[k + 1]'hi ≠ C.reverse.es[k]'hk := by
              intro heq
              have hinj := (List.nodup_iff_injective_getElem.mp C.reverse.es_nodup) (a₁ := ⟨k + 1, hi⟩) (a₂ := ⟨k, hk⟩) heq
              simp at hinj
            have hidx_k : (if C.reverse.isCycle then (k + 1) % C.reverse.es.length else k + 1) = k + 1 := by
              cases hc : C.reverse.isCycle
              · simp
              · simp [Nat.mod_eq_of_lt hi]
            have hprev_tail : (O.dir (C.reverse.es[k]'hk)).1 =
                C.reverse.vs[k + 1]'(by cases hc : C.reverse.isCycle <;> simp [hc] at hlen ⊢ <;> omega) := by
              have := congrArg Prod.fst hprev
              simpa [hidx_k] using this
            have hend_n := C.reverse.ends_spec (k + 1) hi
            have ho_n := O.ends_eq (C.reverse.es[k + 1]'hi) (C.reverse.es_subset _ (List.getElem_mem hi))
            have hsym_n : s((O.dir (C.reverse.es[k + 1]'hi)).1, (O.dir (C.reverse.es[k + 1]'hi)).2) =
                s(C.reverse.vs[k + 1]'(by cases hc : C.reverse.isCycle <;> simp [hc] at hlen ⊢ <;> omega),
                  C.reverse.vs[if C.reverse.isCycle then (k + 1 + 1) % C.reverse.es.length else k + 1 + 1]'(by
                    cases hc : C.reverse.isCycle <;> simp [hc] at hlen ⊢
                    · omega
                    · rw [hlen.1]; exact Nat.mod_lt _ (by omega))) := by
              rw [← ho_n, hend_n]
            rw [Sym2.eq_iff] at hsym_n
            rcases hsym_n with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exfalso
              exact hne_e (O.out_unique (C.reverse.es_subset _ (List.getElem_mem hi))
                (C.reverse.es_subset _ (List.getElem_mem hk)) ha hprev_tail)
            · exact Prod.ext ha hb
      have hlast := hback (C.es.length - 1) (by simp [DirectedComponent.reverse]; omega)
      have he_eq : C.reverse.es[C.es.length - 1]'(by simp [DirectedComponent.reverse]; omega) = C.es[0]'h0 := by
        simp [DirectedComponent.reverse, List.getElem_reverse]
      rw [he_eq] at hlast
      have htail := congrArg Prod.fst hlast
      have htail' : (O.dir (C.es[0]'h0)).1 = C.vs[0]'(by cases hc : C.isCycle <;> have := C.len_spec <;> simp [hc] at this ⊢ <;> omega) := by
        rw [htail]
        by_cases hcyc : C.isCycle = true
        · have hlen := C.len_spec; simp [hcyc] at hlen
          simp only [DirectedComponent.reverse, hcyc, ↓reduceIte, revCycleVs,
            List.getElem_ofFn, List.length_reverse]
          have hmod : (C.es.length - 1 + 1) % C.es.length = 0 := by
            have : C.es.length - 1 + 1 = C.es.length := by omega
            rw [this, Nat.mod_self]
          simp only [hmod, Nat.sub_zero, Nat.mod_self]
        · have hcycf : C.isCycle = false := by cases h : C.isCycle <;> simp_all
          have hlen := C.len_spec; simp [hcycf] at hlen
          simp only [DirectedComponent.reverse, hcycf, Bool.false_eq_true, ↓reduceIte,
            List.getElem_reverse, List.length_reverse]
          congr 1; omega
      have hne_end := O.tail_ne_head (C.es_subset _ (List.getElem_mem h0))
      rw [h1, h2] at hne_end
      rw [htail'] at h1
      exact hne_end h1.symm

/-- Decomposition of an `OrientedSubgraph G F` into vertex-disjoint directed path and
cycle components that all respect the given orientation `O`. -/
lemma oriented_decomp [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) (F : Finset E) (O : OrientedSubgraph G F) :
    ∃ cs : List (DirectedComponent G F),
      (∀ C ∈ cs, C.RespectsOrientation O) ∧
      (∀ e ∈ F, ∃ C ∈ cs, e ∈ C.es) ∧
      (∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
        ∀ v, v ∈ (cs[i]'hi).vs → v ∉ (cs[j]'hj).vs) := by
  classical
  obtain ⟨cs, hcov, hdisj⟩ := maxDegTwo_decomp G F O.deg_le_two
  let align : DirectedComponent G F → DirectedComponent G F := fun C =>
    if C.RespectsOrientation O then C else C.reverse
  have halign_vs : ∀ C v, v ∈ (align C).vs ↔ v ∈ C.vs := by
    intro C v; simp only [align]
    split_ifs
    · rfl
    · cases hcyc : C.isCycle
      · simp [DirectedComponent.reverse, hcyc]
      · simp only [DirectedComponent.reverse, hcyc, ↓reduceIte]
        constructor
        · exact revCycleVs_mem
        · intro hv
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
          simp only [revCycleVs, List.mem_ofFn]
          refine ⟨⟨(C.vs.length - j) % C.vs.length, Nat.mod_lt _ (by omega)⟩, ?_⟩
          congr 1
          by_cases hj0 : j = 0
          · subst hj0; simp
          · dsimp only
            rw [Nat.mod_eq_of_lt (by omega : C.vs.length - j < C.vs.length)]
            have : C.vs.length - (C.vs.length - j) = j := by omega
            rw [this, Nat.mod_eq_of_lt hj]
  have halign_es : ∀ C e, e ∈ (align C).es ↔ e ∈ C.es := by
    intro C e; simp only [align]
    split_ifs
    · rfl
    · simp [DirectedComponent.reverse]
  refine ⟨cs.map align, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hD
    simp only [align]
    split_ifs with h
    · exact h
    · exact (C.respects_or_reverse O).resolve_left h
  · intro e he
    obtain ⟨C, hC, heC⟩ := hcov e he
    exact ⟨align C, List.mem_map.mpr ⟨C, hC, rfl⟩, (halign_es C e).mpr heC⟩
  · intro i j hi hj hij v hv
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at hv ⊢
    rw [halign_vs] at hv ⊢
    exact hdisj i j hi hj hij v hv

end OrientedDecomp

end LocalListEdgeColouring
