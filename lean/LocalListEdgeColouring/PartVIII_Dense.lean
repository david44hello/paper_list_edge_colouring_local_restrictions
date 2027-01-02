-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalListEdgeColouring.PartVIII_Sharp
public import LocalListEdgeColouring.PartVIII_Third

import Mathlib.Tactic

@[expose] public section

namespace LocalListEdgeColouring

/-!
# Part VIII (Section 49): Proposition 49.3 (`z:prop:dense`) — Sharp Simultaneous One-Third Bounds

For every positive even `k`, constructs:
1. A connected simple cubic graph on `9 * k` vertices with perfect matching `N`,
   complementary directed Hamilton cycle `F`, and 3-element lists from `Fin 4`, having
   `3 * (k / 2)` unmarked edges (all in `𝒞`), where every proper list colouring has at
   least `k` bad ends and at least `k / 2` bad edges, attained simultaneously.
2. A connected simple graph on `9 * k + 2` vertices with perfect matching `N` and
   complementary directed Hamilton path `F` attaining the same minima and `|𝒞| = 3 * (k / 2)`.
-/

section DenseCycle

variable (k : ℕ)

-- Dense cycle construction definitions are in `LocalListEdgeColouring.PaperDefs`.

/-- Helper: predecessor vertex along the `9k`-cycle. -/
def densePrevV {k : ℕ} (hk : 0 < k) (v : DenseCycleV k) : DenseCycleV k :=
  if h : 0 < v.2.1 then (v.1, ⟨v.2.1 - 1, by omega⟩)
  else (⟨(v.1.1 + k - 1) % k, Nat.mod_lt _ hk⟩, 8)

lemma denseNextV_prevV {k : ℕ} (hk : 0 < k) (v : DenseCycleV k) :
    denseNextV hk (densePrevV hk v) = v := by
  rcases v with ⟨b, ⟨r, hr⟩⟩
  simp only [densePrevV, denseNextV]
  by_cases hr0 : 0 < r
  · simp only [dif_pos hr0, show r - 1 < 8 by omega, ↓reduceDIte]
    ext <;> dsimp <;> omega
  · have hr_eq : r = 0 := by omega
    subst hr_eq
    simp only [lt_self_iff_false, dite_false]
    ext
    · dsimp
      by_cases hb0 : b.1 = 0
      · rw [hb0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
        have : k - 1 + 1 = k := by omega
        rw [this, Nat.mod_self]
      · have h1 : b.1 + k - 1 = (b.1 - 1) + k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : b.1 - 1 < k)]
        have h2 : b.1 - 1 + 1 = b.1 := by omega
        rw [h2, Nat.mod_eq_of_lt b.2]
    · rfl

lemma densePrevV_nextV {k : ℕ} (hk : 0 < k) (v : DenseCycleV k) :
    densePrevV hk (denseNextV hk v) = v := by
  rcases v with ⟨b, ⟨r, hr⟩⟩
  simp only [denseNextV, densePrevV]
  by_cases hr8 : r < 8
  · simp only [hr8, ↓reduceDIte, show 0 < r + 1 by omega]
    ext <;> dsimp <;> omega
  · have hr_eq : r = 8 := by omega
    subst hr_eq
    simp only [lt_self_iff_false, dite_false]
    ext
    · dsimp
      by_cases hbl : b.1 + 1 = k
      · rw [hbl, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : b.1 + 1 < k)]
        have h1 : b.1 + 1 + k - 1 = b.1 + k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
    · rfl

/-- Unique matching edge incident to `(b, r)` in `GDenseCycle`. -/
def denseMatchOf {k : ℕ} (heven : k % 2 = 0) (v : DenseCycleV k) : DenseCycleE k :=
  match v.2.1 with
  | 0 => Sum.inr (Sum.inr (⟨v.1.1 / 2, by omega⟩, 0))
  | 1 => Sum.inr (Sum.inl (v.1, 1))
  | 2 => Sum.inr (Sum.inl (v.1, 2))
  | 3 => Sum.inr (Sum.inr (⟨v.1.1 / 2, by omega⟩, 2))
  | 4 => Sum.inr (Sum.inl (v.1, 0))
  | 5 => Sum.inr (Sum.inl (v.1, 1))
  | 6 => Sum.inr (Sum.inr (⟨v.1.1 / 2, by omega⟩, 1))
  | 7 => Sum.inr (Sum.inl (v.1, 0))
  | _ => Sum.inr (Sum.inl (v.1, 2))

lemma denseMatchOf_mem_N {k : ℕ} (heven : k % 2 = 0) (v : DenseCycleV k) :
    denseMatchOf heven v ∈ NDenseCycle k := by
  rcases v with ⟨b, r⟩; fin_cases r <;> simp [denseMatchOf, NDenseCycle]

lemma denseMatchOf_inc {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) (v : DenseCycleV k) :
    (GDenseCycle hk heven).Inc v (denseMatchOf heven v) := by
  rcases v with ⟨b, r⟩
  fin_cases r <;>
    simp only [Multigraph.Inc, denseMatchOf, GDenseCycle, denseMarkEnds, denseUnmarkEnds, denseUnmarkPos, Sym2.mem_iff]
  all_goals try (left; rfl)
  all_goals try (right; rfl)
  · by_cases hpar : b.1 % 2 = 0
    · left; ext; dsimp; omega; rfl
    · right; ext; dsimp; omega; rfl
  · by_cases hpar : b.1 % 2 = 0
    · left; ext; dsimp; omega; rfl
    · right; ext; dsimp; omega; rfl
  · by_cases hpar : b.1 % 2 = 0
    · left; ext; dsimp; omega; rfl
    · right; ext; dsimp; omega; rfl

lemma denseCycle_inc_N_eq {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) (v : DenseCycleV k) (e : DenseCycleE k)
    (heN : e ∈ NDenseCycle k) (hinc : (GDenseCycle hk heven).Inc v e) :
    e = denseMatchOf heven v := by
  rcases v with ⟨b, r⟩
  rcases e with _ | (⟨b', t⟩ | ⟨p, t⟩)
  · simp [NDenseCycle] at heN
  · simp only [Multigraph.Inc, GDenseCycle, Sym2.mem_iff] at hinc
    fin_cases t <;> simp only [denseMarkEnds, Prod.mk.injEq] at hinc <;>
      rcases hinc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · simp only [Multigraph.Inc, GDenseCycle, denseUnmarkEnds, Sym2.mem_iff, Prod.mk.injEq] at hinc
    fin_cases t <;> simp only [denseUnmarkPos] at hinc <;>
      rcases hinc with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
      (have hbv := congrArg Fin.val hb; dsimp at hbv;
       have hp : p = ⟨b.1 / 2, by omega⟩ := Fin.ext (by dsimp; omega);
       rw [hp]; rfl)

lemma denseCycle_pm {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    (GDenseCycle hk heven).IsPerfectMatching (NDenseCycle k) := by
  refine ⟨fun v e₁ e₂ h₁ h₂ i₁ i₂ => ?_, fun v => ⟨denseMatchOf heven v, denseMatchOf_mem_N heven v, denseMatchOf_inc hk heven v⟩⟩
  rw [denseCycle_inc_N_eq hk heven v e₁ h₁ i₁, denseCycle_inc_N_eq hk heven v e₂ h₂ i₂]

lemma denseCycle_incEdgesIn_F {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) (v : DenseCycleV k) :
    (GDenseCycle hk heven).incEdgesIn (Finset.univ \ NDenseCycle k) v = {Sum.inl (densePrevV hk v), Sum.inl v} := by
  ext e
  simp only [Multigraph.mem_incEdgesIn, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hnN, hinc⟩
    rcases e with w | _
    · simp only [Multigraph.Inc, GDenseCycle, Sym2.mem_iff] at hinc
      rcases hinc with rfl | h
      · exact Or.inr rfl
      · left; congr 1; rw [h, densePrevV_nextV]
    · simp [NDenseCycle] at hnN
  · rintro (rfl | rfl)
    · refine ⟨by simp [NDenseCycle], ?_⟩
      change v ∈ s(densePrevV hk v, denseNextV hk (densePrevV hk v))
      rw [denseNextV_prevV]; simp
    · exact ⟨by simp [NDenseCycle], by change v ∈ s(v, denseNextV hk v); simp⟩

lemma denseCycle_degF {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) (v : DenseCycleV k) :
    (GDenseCycle hk heven).degreeIn (Finset.univ \ NDenseCycle k) v = 2 := by
  unfold Multigraph.degreeIn
  rw [denseCycle_incEdgesIn_F hk heven v, Finset.card_pair]
  intro h; injection h with h'
  have := denseNextV_prevV hk v
  rw [h'] at this
  exact (GDenseCycle hk heven).loopless (Sum.inl v) (by simp [GDenseCycle, this])

lemma denseCycle_cubic {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    (GDenseCycle hk heven).IsCubic := by
  intro v
  have hinc : (GDenseCycle hk heven).incEdges v =
      (GDenseCycle hk heven).incEdgesIn (Finset.univ \ NDenseCycle k) v ∪ {denseMatchOf heven v} := by
    ext e; simp only [Multigraph.mem_incEdges, Finset.mem_union, Multigraph.mem_incEdgesIn,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_cases heN : e ∈ NDenseCycle k
      · exact Or.inr (denseCycle_inc_N_eq hk heven v e heN h)
      · exact Or.inl ⟨heN, h⟩
    · rintro (⟨_, h⟩ | rfl); exact h; exact denseMatchOf_inc hk heven v
  have hdisj : Disjoint ((GDenseCycle hk heven).incEdgesIn (Finset.univ \ NDenseCycle k) v) {denseMatchOf heven v} := by
    rw [Finset.disjoint_singleton_right, Multigraph.mem_incEdgesIn]
    intro h; exact (Finset.mem_sdiff.mp h.1).2 (denseMatchOf_mem_N heven v)
  unfold Multigraph.degree
  rw [hinc, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  have h2 := denseCycle_degF hk heven v
  unfold Multigraph.degreeIn at h2; omega

lemma denseCycle_simple {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    (GDenseCycle hk heven).IsSimple := by
  have hk2 : 2 ≤ k := by omega
  intro e₁ e₂ hend
  -- Note: `Sum.inl (b, r)` connects vertices at cyclic distance 1 (`r` to `r+1`, or `(b,8)` to `(b+1,0)`).
  -- `Sum.inr (Sum.inl (b, t))` connects `(b,4)-(b,7)`, `(b,1)-(b,5)`, `(b,2)-(b,8)` (same block, distance ≥ 3!).
  -- `Sum.inr (Sum.inr (p, t))` connects `(2p, r)-(2p+1, r)` (same local coordinate `r`, distinct blocks!).
  rcases e₁ with ⟨b₁, r₁⟩ | (⟨b₁, t₁⟩ | ⟨p₁, t₁⟩) <;>
    rcases e₂ with ⟨b₂, r₂⟩ | (⟨b₂, t₂⟩ | ⟨p₂, t₂⟩)
  · simp only [GDenseCycle, denseNextV, Sym2.eq_iff] at hend
    by_cases hr1 : r₁.1 < 8 <;> by_cases hr2 : r₂.1 < 8 <;> simp only [hr1, hr2, ↓reduceDIte] at hend
    · rcases hend with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact congrArg Sum.inl h1
      · exfalso
        have c1 := congrArg (fun x : DenseCycleV k => x.2.1) h1
        have c2 := congrArg (fun x : DenseCycleV k => x.2.1) h2
        dsimp at c1 c2; omega
    · rcases hend with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exfalso; have c1 := congrArg (fun x : DenseCycleV k => x.2.1) h1; dsimp at c1; omega
      · exfalso
        have c1 := congrArg (fun x : DenseCycleV k => x.2.1) h1
        have c2 := congrArg (fun x : DenseCycleV k => x.2.1) h2
        dsimp at c1 c2; omega
    · rcases hend with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exfalso; have c1 := congrArg (fun x : DenseCycleV k => x.2.1) h1; dsimp at c1; omega
      · exfalso
        have c1 := congrArg (fun x : DenseCycleV k => x.2.1) h1
        have c2 := congrArg (fun x : DenseCycleV k => x.2.1) h2
        dsimp at c1 c2; omega
    · rcases hend with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg Sum.inl h1
      · exfalso; have c1 := congrArg (fun x : DenseCycleV k => x.2.1) h1; dsimp at c1; omega
  · exfalso; simp only [GDenseCycle, denseNextV, Sym2.eq_iff] at hend
    by_cases hr1 : r₁.1 < 8 <;> simp only [hr1, ↓reduceDIte] at hend <;>
      fin_cases t₂ <;> simp only [denseMarkEnds, Prod.mk.injEq] at hend <;>
      rcases hend with ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ | ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ <;>
      (have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega)
  · exfalso; simp only [GDenseCycle, denseNextV, denseUnmarkEnds, Sym2.eq_iff] at hend
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have c1 := congrArg (fun x : DenseCycleV k => x.2.1) h1
      have c2 := congrArg (fun x : DenseCycleV k => x.2.1) h2
      by_cases hr1 : r₁.1 < 8 <;> simp only [hr1, ↓reduceDIte] at c2 <;> dsimp at c1 c2 <;> omega
    · have c1 := congrArg (fun x : DenseCycleV k => x.2.1) h1
      have c2 := congrArg (fun x : DenseCycleV k => x.2.1) h2
      by_cases hr1 : r₁.1 < 8 <;> simp only [hr1, ↓reduceDIte] at c2 <;> dsimp at c1 c2 <;> omega
  · exfalso; simp only [GDenseCycle, denseNextV, Sym2.eq_iff] at hend
    by_cases hr2 : r₂.1 < 8 <;> simp only [hr2, ↓reduceDIte] at hend <;>
      fin_cases t₁ <;> simp only [denseMarkEnds, Prod.mk.injEq] at hend <;>
      rcases hend with ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ | ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ <;>
      (have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega)
  · simp only [GDenseCycle, Sym2.eq_iff] at hend
    fin_cases t₁ <;> fin_cases t₂ <;> simp only [denseMarkEnds, Prod.mk.injEq] at hend <;>
      rcases hend with ⟨⟨h1, h2⟩, ⟨_, _⟩⟩ | ⟨⟨h1, h2⟩, ⟨_, _⟩⟩ <;>
      first | (exfalso; have := congrArg Fin.val h2; dsimp at *; omega) | (rw [h1])
  · exfalso; simp only [GDenseCycle, denseUnmarkEnds, Sym2.eq_iff] at hend
    fin_cases t₁ <;> fin_cases t₂ <;> simp only [denseMarkEnds, denseUnmarkPos, Prod.mk.injEq] at hend <;>
      rcases hend with ⟨⟨_, h1⟩, ⟨_, _⟩⟩ | ⟨⟨_, h1⟩, ⟨_, _⟩⟩ <;>
      (have := congrArg Fin.val h1; dsimp at *; omega)
  · exfalso; simp only [GDenseCycle, denseNextV, denseUnmarkEnds, Sym2.eq_iff] at hend
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have c1 := congrArg (fun x : DenseCycleV k => x.2.1) h1
      have c2 := congrArg (fun x : DenseCycleV k => x.2.1) h2
      by_cases hr2 : r₂.1 < 8 <;> simp only [hr2, ↓reduceDIte] at c2 <;> dsimp at c1 c2 <;> omega
    · have c1 := congrArg (fun x : DenseCycleV k => x.2.1) h1
      have c2 := congrArg (fun x : DenseCycleV k => x.2.1) h2
      by_cases hr2 : r₂.1 < 8 <;> simp only [hr2, ↓reduceDIte] at c1 <;> dsimp at c1 c2 <;> omega
  · exfalso; simp only [GDenseCycle, denseUnmarkEnds, Sym2.eq_iff] at hend
    fin_cases t₁ <;> fin_cases t₂ <;> simp only [denseMarkEnds, denseUnmarkPos, Prod.mk.injEq] at hend <;>
      rcases hend with ⟨⟨_, h1⟩, ⟨_, _⟩⟩ | ⟨⟨_, h1⟩, ⟨_, _⟩⟩ <;>
      (have := congrArg Fin.val h1; dsimp at *; omega)
  · simp only [GDenseCycle, denseUnmarkEnds, Sym2.eq_iff] at hend
    fin_cases t₁ <;> fin_cases t₂ <;> simp only [denseUnmarkPos, Prod.mk.injEq] at hend <;>
      rcases hend with ⟨⟨h1, h2⟩, ⟨_, _⟩⟩ | ⟨⟨h1, h2⟩, ⟨_, _⟩⟩
    all_goals try (exfalso; have := congrArg Fin.val h2; dsimp at *; omega)
    all_goals try (have hp : p₁ = p₂ := Fin.ext (by have := congrArg Fin.val h1; dsimp at *; omega); rw [hp])
    all_goals (exfalso; have := congrArg Fin.val h1; dsimp at *; omega)

lemma denseCycle_connected {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    (GDenseCycle hk heven).IsConnected := by
  -- Every vertex `(b, r)` is reachable from `(0, 0)` along the Hamilton cycle!
  have hfrom0 : ∀ (n : ℕ), (GDenseCycle hk heven).ReachableIn Finset.univ (⟨0, hk⟩, 0)
      (⟨(n / 9) % k, Nat.mod_lt _ hk⟩, ⟨n % 9, Nat.mod_lt _ (by decide)⟩) := by
    intro n; induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ m ihm =>
        apply ihm.tail
        refine ⟨Sum.inl (⟨(m / 9) % k, Nat.mod_lt _ hk⟩, ⟨m % 9, Nat.mod_lt _ (by decide)⟩), Finset.mem_univ _, ?_⟩
        simp only [GDenseCycle, denseNextV]
        by_cases hr : m % 9 < 8
        · simp only [hr, ↓reduceDIte]
          have h1 : (m + 1) / 9 = m / 9 := by omega
          have h2 : (m + 1) % 9 = m % 9 + 1 := by omega
          exact congrArg (fun x => s(_, x)) (Prod.ext (Fin.ext (by dsimp; rw [h1])) (Fin.ext (by dsimp; omega)))
        · simp only [hr, ↓reduceDIte]
          have h1 : (m + 1) / 9 = m / 9 + 1 := by omega
          have h2 : (m + 1) % 9 = 0 := by omega
          have hmod : ((m / 9) % k + 1) % k = (m / 9 + 1) % k :=
            Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
          exact congrArg (fun x => s(_, x)) (Prod.ext (Fin.ext (by dsimp; rw [h1, hmod])) (Fin.ext (by dsimp; omega)))
  intro u v
  have hu : (GDenseCycle hk heven).ReachableIn Finset.univ (⟨0, hk⟩, 0) u := by
    have h := hfrom0 (9 * u.1.1 + u.2.1)
    have h1 : (9 * u.1.1 + u.2.1) / 9 = u.1.1 := by omega
    have h2 : (9 * u.1.1 + u.2.1) % 9 = u.2.1 := by omega
    simpa [h1, h2, Nat.mod_eq_of_lt u.1.2] using h
  have hv : (GDenseCycle hk heven).ReachableIn Finset.univ (⟨0, hk⟩, 0) v := by
    have h := hfrom0 (9 * v.1.1 + v.2.1)
    have h1 : (9 * v.1.1 + v.2.1) / 9 = v.1.1 := by omega
    have h2 : (9 * v.1.1 + v.2.1) % 9 = v.2.1 := by omega
    simpa [h1, h2, Nat.mod_eq_of_lt v.1.2] using h
  exact (Multigraph.reachableIn_symm hu).trans hv

/-- Exact characterization of marked edges in `GDenseCycle`: precisely `Sum.inr (Sum.inl _)`. -/
lemma denseCycle_marked_iff {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) (e : DenseCycleE k) :
    IsMarkedEdge (GDenseCycle hk heven) (LDenseCycle k) (NDenseCycle k) (ODenseCycle hk heven) e ↔
    ∃ b t, e = Sum.inr (Sum.inl (b, t)) := by
  constructor
  · rintro ⟨heN, v, e', hve, _, he'F, hdir, hLeq⟩
    rcases e with _ | (⟨b, t⟩ | ⟨p, t⟩)
    · simp [NDenseCycle] at heN
    · exact ⟨b, t, rfl⟩
    · exfalso
      rcases e' with ⟨b', r'⟩ | _
      · simp only [ODenseCycle] at hdir
        subst hdir
        have heq := denseCycle_inc_N_eq hk heven (b', r') _ heN hve
        fin_cases r' <;> simp [denseMatchOf] at heq
        · rcases heq with ⟨_, rfl⟩; simp [LDenseCycle, triple023, triple012] at hLeq; exact absurd hLeq (by decide)
        · rcases heq with ⟨_, rfl⟩; simp [LDenseCycle, triple123, triple012] at hLeq; exact absurd hLeq (by decide)
        · rcases heq with ⟨_, rfl⟩; simp [LDenseCycle, triple013, triple012] at hLeq; exact absurd hLeq (by decide)
      · simp [NDenseCycle] at he'F
  · rintro ⟨b, t, rfl⟩
    refine ⟨by simp [NDenseCycle], ?_⟩
    fin_cases t
    · exact ⟨(b, 4), Sum.inl (b, 4), by simp [Multigraph.Inc, GDenseCycle, denseMarkEnds],
        denseCycle_degF hk heven _, by simp [NDenseCycle], rfl, rfl⟩
    · exact ⟨(b, 1), Sum.inl (b, 1), by simp [Multigraph.Inc, GDenseCycle, denseMarkEnds],
        denseCycle_degF hk heven _, by simp [NDenseCycle], rfl, rfl⟩
    · exact ⟨(b, 2), Sum.inl (b, 2), by simp [Multigraph.Inc, GDenseCycle, denseMarkEnds],
        denseCycle_degF hk heven _, by simp [NDenseCycle], rfl, rfl⟩

/-- Every block `b : Fin k` contains at least one bad end among `(b, 0), (b, 3), (b, 6)`
under ANY proper list colouring `c` of `GDenseCycle`! -/
lemma denseCycle_block_has_bad_end {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0)
    (c : DenseCycleE k → Fin 4) (hc : (GDenseCycle hk heven).IsProperListColoring (LDenseCycle k) c)
    (b : Fin k) :
    ∃ r : Fin 9, (r = 0 ∨ r = 3 ∨ r = 6) ∧
      IsBadEnd (GDenseCycle hk heven) (LDenseCycle k) (NDenseCycle k) (ODenseCycle hk heven) c (b, r) := by
  rcases hc with ⟨hcL, hcP⟩
  by_contra hno; push Not at hno
  let G := GDenseCycle hk heven
  let F := Finset.univ \ NDenseCycle k
  have hnot_bad : ∀ r : Fin 9, (r = 0 ∨ r = 3 ∨ r = 6) →
      ¬ (2 ≤ ((G.incEdgesIn F (b, r)).image c ∩ LDenseCycle k (denseMatchOf heven (b, r))).card) := by
    intro r hr h2
    apply hno r hr
    refine ⟨denseMatchOf heven (b, r), denseMatchOf_mem_N heven _, ?_, denseMatchOf_inc hk heven _, h2⟩
    rw [denseCycle_marked_iff]; rcases hr with rfl | rfl | rfl <;> simp [denseMatchOf]
  -- Arrival edge at `(b, 0)` is `Sum.inl (bPrev, 8)` with list `triple023`!
  let bPrev : Fin k := ⟨(b.1 + k - 1) % k, Nat.mod_lt _ hk⟩
  have hprev0 : densePrevV hk (b, 0) = (bPrev, 8) := rfl
  have hinc_prev0 : G.Inc (b, 0) (Sum.inl (bPrev, 8)) := by
    have := denseCycle_incEdgesIn_F hk heven (b, 0)
    have hmem : Sum.inl (bPrev, 8) ∈ G.incEdgesIn F (b, 0) := by rw [this, hprev0]; simp
    exact (Multigraph.mem_incEdgesIn.mp hmem).2
  have hc_p1B1 : c (Sum.inl (b, 0)) = 1 := by
    have hmem : c (Sum.inl (b, 0)) ∈ triple012 := hcL (Sum.inl (b, 0))
    have harr : c (Sum.inl (bPrev, 8)) ∈ triple023 := hcL (Sum.inl (bPrev, 8))
    have hne : c (Sum.inl (bPrev, 8)) ≠ c (Sum.inl (b, 0)) :=
      hcP (b, 0) _ _ (by intro h; injection h with h'; have := congrArg (fun x : DenseCycleV k => x.2.1) h'; dsimp at this; omega)
        hinc_prev0 (by change (b, 0) ∈ s((b, 0), _); simp)
    by_contra hne1
    have hmem023 : c (Sum.inl (b, 0)) ∈ triple023 := by
      generalize hx : c (Sum.inl (b, 0)) = x at hmem hne1 ⊢
      fin_cases x <;> simp_all [triple012, triple023]
    have hLm : LDenseCycle k (denseMatchOf heven (b, 0)) = triple023 := rfl
    exact hnot_bad 0 (Or.inl rfl) (hLm.symm ▸ two_colors_of_mem_both G F c (b, 0) triple023
      (Sum.inl (bPrev, 8)) (Sum.inl (b, 0)) (by simp [F, NDenseCycle]) (by simp [F, NDenseCycle])
      hinc_prev0 (by change (b, 0) ∈ s((b, 0), _); simp) hne harr hmem023)
  have hc_p2A2 : c (Sum.inl (b, 6)) = 2 := by
    have hmem : c (Sum.inl (b, 6)) ∈ triple012 := hcL (Sum.inl (b, 6))
    have harr : c (Sum.inl (b, 5)) ∈ triple013 := hcL (Sum.inl (b, 5))
    have hinc5 : G.Inc (b, 6) (Sum.inl (b, 5)) := by change (b, 6) ∈ s((b, 5), denseNextV hk (b, 5)); simp [denseNextV]
    have hne : c (Sum.inl (b, 5)) ≠ c (Sum.inl (b, 6)) :=
      hcP (b, 6) _ _ (by simp [Fin.ext_iff]) hinc5 (by change (b, 6) ∈ s((b, 6), _); simp)
    by_contra hne2
    have hmem013 : c (Sum.inl (b, 6)) ∈ triple013 := by
      generalize hx : c (Sum.inl (b, 6)) = x at hmem hne2 ⊢
      fin_cases x <;> simp_all [triple012, triple013]
    have hLm : LDenseCycle k (denseMatchOf heven (b, 6)) = triple013 := rfl
    exact hnot_bad 6 (Or.inr (Or.inr rfl)) (hLm.symm ▸ two_colors_of_mem_both G F c (b, 6) triple013
      (Sum.inl (b, 5)) (Sum.inl (b, 6)) (by simp [F, NDenseCycle]) (by simp [F, NDenseCycle])
      hinc5 (by change (b, 6) ∈ s((b, 6), _); simp) hne harr hmem013)
  have hc_q0 : c (Sum.inl (b, 2)) = 0 ∨ c (Sum.inl (b, 3)) = 0 := by
    by_contra hno0; push Not at hno0
    have h2 : c (Sum.inl (b, 2)) ∈ triple123 := by
      have hm := hcL (Sum.inl (b, 2)); have hn0 := hno0.1
      generalize hx : c (Sum.inl (b, 2)) = x at hm hn0 ⊢
      fin_cases x <;> simp_all [triple012, triple123]
    have h3 : c (Sum.inl (b, 3)) ∈ triple123 := by
      have hm := hcL (Sum.inl (b, 3)); have hn0 := hno0.2
      generalize hx : c (Sum.inl (b, 3)) = x at hm hn0 ⊢
      fin_cases x <;> simp_all [triple012, triple123]
    have hinc2 : G.Inc (b, 3) (Sum.inl (b, 2)) := by change (b, 3) ∈ s((b, 2), denseNextV hk (b, 2)); simp [denseNextV]
    have hne : c (Sum.inl (b, 2)) ≠ c (Sum.inl (b, 3)) :=
      hcP (b, 3) _ _ (by simp [Fin.ext_iff]) hinc2 (by change (b, 3) ∈ s((b, 3), _); simp)
    have hLm : LDenseCycle k (denseMatchOf heven (b, 3)) = triple123 := rfl
    exact hnot_bad 3 (Or.inr (Or.inl rfl)) (hLm.symm ▸ two_colors_of_mem_both G F c (b, 3) triple123
      (Sum.inl (b, 2)) (Sum.inl (b, 3)) (by simp [F, NDenseCycle]) (by simp [F, NDenseCycle])
      hinc2 (by change (b, 3) ∈ s((b, 3), _); simp) hne h2 h3)
  have hnot3 : ∀ e : DenseCycleE k, LDenseCycle k e = triple012 → c e ≠ 3 := by
    intro e he h3; have := hcL e; rw [he, h3] at this; simp [triple012] at this
  exact block_triangle_obstruction
    (c (Sum.inr (Sum.inl (b, 0)))) (c (Sum.inr (Sum.inl (b, 1)))) (c (Sum.inr (Sum.inl (b, 2))))
    (c (Sum.inl (b, 0))) (c (Sum.inl (b, 1))) (c (Sum.inl (b, 2))) (c (Sum.inl (b, 3)))
    (c (Sum.inl (b, 4))) (c (Sum.inl (b, 6))) (c (Sum.inl (b, 7)))
    (hnot3 _ rfl) (hnot3 _ rfl) (hnot3 _ rfl)
    (hnot3 _ rfl) (hnot3 _ rfl) (hnot3 _ rfl) (hnot3 _ rfl) (hnot3 _ rfl)
    hc_p1B1 hc_p2A2
    (hcP (b, 1) _ _ (by simp [Fin.ext_iff]) (by change (b, 1) ∈ s((b, 0), denseNextV hk (b, 0)); simp [denseNextV]) (by change (b, 1) ∈ s((b, 1), _); simp))
    (hcP (b, 1) _ _ (by simp) (by change (b, 1) ∈ s((b, 0), denseNextV hk (b, 0)); simp [denseNextV]) (by change (b, 1) ∈ s((b, 1), (b, 5)); simp))
    (hcP (b, 1) _ _ (by simp) (by change (b, 1) ∈ s((b, 1), _); simp) (by change (b, 1) ∈ s((b, 1), (b, 5)); simp))
    (hcP (b, 2) _ _ (by simp [Fin.ext_iff]) (by change (b, 2) ∈ s((b, 1), denseNextV hk (b, 1)); simp [denseNextV]) (by change (b, 2) ∈ s((b, 2), _); simp))
    (hcP (b, 2) _ _ (by simp) (by change (b, 2) ∈ s((b, 1), denseNextV hk (b, 1)); simp [denseNextV]) (by change (b, 2) ∈ s((b, 2), (b, 8)); simp))
    (hcP (b, 2) _ _ (by simp) (by change (b, 2) ∈ s((b, 2), _); simp) (by change (b, 2) ∈ s((b, 2), (b, 8)); simp))
    (hcP (b, 3) _ _ (by simp [Fin.ext_iff]) (by change (b, 3) ∈ s((b, 2), denseNextV hk (b, 2)); simp [denseNextV]) (by change (b, 3) ∈ s((b, 3), _); simp))
    (hcP (b, 4) _ _ (by simp [Fin.ext_iff]) (by change (b, 4) ∈ s((b, 3), denseNextV hk (b, 3)); simp [denseNextV]) (by change (b, 4) ∈ s((b, 4), _); simp))
    (hcP (b, 4) _ _ (by simp) (by change (b, 4) ∈ s((b, 3), denseNextV hk (b, 3)); simp [denseNextV]) (by change (b, 4) ∈ s((b, 4), (b, 7)); simp))
    (hcP (b, 4) _ _ (by simp) (by change (b, 4) ∈ s((b, 4), _); simp) (by change (b, 4) ∈ s((b, 4), (b, 7)); simp))
    (hcP (b, 5) _ _ (by simp) (by change (b, 5) ∈ s((b, 4), denseNextV hk (b, 4)); simp [denseNextV]) (by change (b, 5) ∈ s((b, 1), (b, 5)); simp))
    (hcP (b, 7) _ _ (by simp [Fin.ext_iff]) (by change (b, 7) ∈ s((b, 6), denseNextV hk (b, 6)); simp [denseNextV]) (by change (b, 7) ∈ s((b, 7), _); simp))
    (hcP (b, 7) _ _ (by simp) (by change (b, 7) ∈ s((b, 6), denseNextV hk (b, 6)); simp [denseNextV]) (by change (b, 7) ∈ s((b, 4), (b, 7)); simp))
    (hcP (b, 7) _ _ (by simp) (by change (b, 7) ∈ s((b, 7), _); simp) (by change (b, 7) ∈ s((b, 4), (b, 7)); simp))
    (hcP (b, 8) _ _ (by simp) (by change (b, 8) ∈ s((b, 7), denseNextV hk (b, 7)); simp [denseNextV]) (by change (b, 8) ∈ s((b, 2), (b, 8)); simp))
    hc_q0

/-- Explicit witness colouring `cDenseCycleWitness` is proper and attains EXACTLY `k` bad ends
and `k / 2` bad edges! -/
lemma denseCycle_witness_proper {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    (GDenseCycle hk heven).IsProperListColoring (LDenseCycle k) (cDenseCycleWitness k) := by
  refine ⟨?_, ?_⟩
  · intro e
    rcases e with ⟨b, r⟩ | (⟨b, t⟩ | ⟨p, t⟩)
    · fin_cases r <;> simp [cDenseCycleWitness, LDenseCycle, triple012, triple013, triple023]
    · fin_cases t <;> simp [cDenseCycleWitness, LDenseCycle, triple012]
    · fin_cases t <;> simp [cDenseCycleWitness, LDenseCycle, triple023, triple013, triple123]
  · intro v e₁ e₂ hne h₁ h₂
    -- At vertex `v = (b, r)`, the 3 incident edges are `Sum.inl (densePrevV v)`, `Sum.inl v`, `denseMatchOf v`!
    have hmem : ∀ e, (GDenseCycle hk heven).Inc v e →
        e = Sum.inl (densePrevV hk v) ∨ e = Sum.inl v ∨ e = denseMatchOf heven v := by
      intro e hinc
      by_cases heN : e ∈ NDenseCycle k
      · exact Or.inr (Or.inr (denseCycle_inc_N_eq hk heven v e heN hinc))
      · have hF := denseCycle_incEdgesIn_F hk heven v
        have hmemF : e ∈ (GDenseCycle hk heven).incEdgesIn (Finset.univ \ NDenseCycle k) v :=
          Multigraph.mem_incEdgesIn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heN⟩, hinc⟩
        rw [hF, Finset.mem_insert, Finset.mem_singleton] at hmemF
        exact hmemF.imp id Or.inl
    rcases v with ⟨b, r⟩
    have hcol_prev : cDenseCycleWitness k (Sum.inl (densePrevV hk (b, r))) =
        match r.1 with | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 0 | 7 => 1 | _ => 0 := by
      fin_cases r <;> simp [densePrevV, cDenseCycleWitness]
    have hcol_cur : cDenseCycleWitness k (Sum.inl (b, r)) =
        match r.1 with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 1 | 7 => 0 | _ => 3 := by
      fin_cases r <;> simp [cDenseCycleWitness]
    have hcol_m : cDenseCycleWitness k (denseMatchOf heven (b, r)) =
        match r.1 with | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 2 | 6 => 3 | 7 => 2 | _ => 2 := by
      fin_cases r <;> simp [denseMatchOf, cDenseCycleWitness]
    rcases hmem e₁ h₁ with rfl | rfl | rfl <;> rcases hmem e₂ h₂ with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [hcol_prev, hcol_cur]; fin_cases r <;> decide
    · rw [hcol_prev, hcol_m]; fin_cases r <;> decide
    · rw [hcol_cur, hcol_prev]; fin_cases r <;> decide
    · exact absurd rfl hne
    · rw [hcol_cur, hcol_m]; fin_cases r <;> decide
    · rw [hcol_m, hcol_prev]; fin_cases r <;> decide
    · rw [hcol_m, hcol_cur]; fin_cases r <;> decide
    · exact absurd rfl hne

/-- Proposition 49.3 (`z:prop:dense`, cubic Hamilton cycle family):
For every positive even `k`, `GDenseCycle hk heven` is a connected simple cubic graph on `9 * k`
vertices with perfect matching `NDenseCycle k` and 3-element lists from `Fin 4`, having
`3 * (k / 2)` unmarked edges (all active and in `𝒞`), such that every proper list colouring has
at least `k` bad ends and at least `k / 2` bad edges, and `cDenseCycleWitness k` attains BOTH
`k` bad ends and `k / 2` bad edges simultaneously. -/
theorem proposition_67_3_dense_cycle {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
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
  classical
  let G := GDenseCycle hk heven
  let N := NDenseCycle k
  let O := ODenseCycle hk heven
  let L := LDenseCycle k
  refine ⟨by simp [DenseCycleV, mul_comm], denseCycle_connected hk heven, denseCycle_simple hk heven,
    denseCycle_cubic hk heven, denseCycle_pm hk heven, ?_, ?_, ?_, ?_⟩
  · intro e; rcases e with ⟨_, r⟩ | (⟨_, t⟩ | ⟨_, t⟩)
    · fin_cases r <;> simp [LDenseCycle, triple012, triple013, triple023]
    · fin_cases t <;> simp [LDenseCycle, triple012]
    · fin_cases t <;> simp [LDenseCycle, triple023, triple013, triple123]
  · -- Exactly `3 * (k / 2)` unmarked edges (`Sum.inr (Sum.inr (p, t))`)!
    have heq : Finset.univ.filter (fun m => m ∈ N ∧ ¬ IsMarkedEdge G L N O m) =
        Finset.univ.image (fun pt : Fin (k / 2) × Fin 3 => (Sum.inr (Sum.inr pt) : DenseCycleE k)) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, G, N, O, L, denseCycle_marked_iff]
      rcases e with _ | (⟨b, t⟩ | ⟨p, t⟩)
      · simp [NDenseCycle]
      · simp [NDenseCycle]
      · simp [NDenseCycle]
    rw [heq, Finset.card_image_of_injective _ (fun a b h => by injection h with h'; injection h')]
    simp [mul_comm]
  · intro c hc
    have hbadEnds_ge : k ≤ (Finset.univ.filter (fun v => IsBadEnd G L N O c v)).card := by
      let f : Fin k → DenseCycleV k := fun b =>
        (b, Classical.choose (denseCycle_block_has_bad_end hk heven c hc b))
      have hfinj : Function.Injective f := fun b₁ b₂ h => congrArg Prod.fst h
      have hfsub : Finset.univ.image f ⊆ Finset.univ.filter (fun v => IsBadEnd G L N O c v) := by
        intro v hv; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec (denseCycle_block_has_bad_end hk heven c hc b)).2⟩
      calc k = (Finset.univ : Finset (Fin k)).card := by simp
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
        _ ≤ _ := Finset.card_le_card hfsub
    have hbadEdges_ge : k / 2 ≤ (Finset.univ.filter (fun m => IsBadEdge G L N O c m)).card := by
      have h2 := badEnds_le_two_mul_badEdges G L N (denseCycle_pm hk heven).1 O c
      omega
    exact ⟨hbadEnds_ge, hbadEdges_ge⟩
  · refine ⟨denseCycle_witness_proper hk heven, ?_, ?_⟩
    · -- Under `cDenseCycleWitness`, `IsBadEnd (b, r) ↔ r = 6`!
      have hbad_iff : ∀ v : DenseCycleV k, IsBadEnd G L N O (cDenseCycleWitness k) v ↔ v.2 = 6 := by
        intro ⟨b, r⟩
        have hF := denseCycle_incEdgesIn_F hk heven (b, r)
        have hcol_prev : cDenseCycleWitness k (Sum.inl (densePrevV hk (b, r))) =
            match r.1 with | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 0 | 7 => 1 | _ => 0 := by
          fin_cases r <;> simp [densePrevV, cDenseCycleWitness]
        have hcol_cur : cDenseCycleWitness k (Sum.inl (b, r)) =
            match r.1 with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 1 | 7 => 0 | _ => 3 := by
          fin_cases r <;> simp [cDenseCycleWitness]
        constructor
        · rintro ⟨m, hmN, hunm, hvm, h2⟩
          rw [denseCycle_inc_N_eq hk heven (b, r) m hmN hvm] at hunm h2
          rw [hF, Finset.image_insert, Finset.image_singleton, hcol_prev, hcol_cur] at h2
          fin_cases r <;>
            simp [G, N, O, L, denseMatchOf, LDenseCycle, denseCycle_marked_iff, triple012, triple013, triple023, triple123] at hunm h2 ⊢
          all_goals (exfalso; revert h2; decide)
        · intro hr6; subst hr6
          refine ⟨denseMatchOf heven (b, 6), denseMatchOf_mem_N heven _, ?_, denseMatchOf_inc hk heven _, ?_⟩
          · rw [denseCycle_marked_iff]; simp [denseMatchOf]
          · rw [hF, Finset.image_insert, Finset.image_singleton, hcol_prev, hcol_cur]
            change 2 ≤ (({0, 1} : Finset (Fin 4)) ∩ triple013).card
            decide
      have heq : Finset.univ.filter (fun v => IsBadEnd G L N O (cDenseCycleWitness k) v) =
          Finset.univ.image (fun b : Fin k => (b, (6 : Fin 9))) := by
        ext v; simp [hbad_iff, Prod.ext_iff, eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
      simp
    · -- Under `cDenseCycleWitness`, `IsBadEdge m ↔ ∃ p, m = Sum.inr (Sum.inr (p, 1))`!
      have hbadE_iff : ∀ m : DenseCycleE k, IsBadEdge G L N O (cDenseCycleWitness k) m ↔
          ∃ p : Fin (k / 2), m = Sum.inr (Sum.inr (p, 1)) := by
        intro m
        constructor
        · rintro ⟨hmN, hunm, ⟨b, r⟩, hvm, h2⟩
          have hbadv : IsBadEnd G L N O (cDenseCycleWitness k) (b, r) := ⟨m, hmN, hunm, hvm, h2⟩
          have hr6 : r = 6 := by
            have hF := denseCycle_incEdgesIn_F hk heven (b, r)
            have hcol_prev : cDenseCycleWitness k (Sum.inl (densePrevV hk (b, r))) =
                match r.1 with | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 0 | 7 => 1 | _ => 0 := by
              fin_cases r <;> simp [densePrevV, cDenseCycleWitness]
            have hcol_cur : cDenseCycleWitness k (Sum.inl (b, r)) =
                match r.1 with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 1 | 7 => 0 | _ => 3 := by
              fin_cases r <;> simp [cDenseCycleWitness]
            rw [denseCycle_inc_N_eq hk heven (b, r) m hmN hvm] at hunm h2
            rw [hF, Finset.image_insert, Finset.image_singleton, hcol_prev, hcol_cur] at h2
            fin_cases r <;>
              simp [G, N, O, L, denseMatchOf, LDenseCycle, denseCycle_marked_iff, triple012, triple013, triple023, triple123] at hunm h2 ⊢
            all_goals (exfalso; revert h2; decide)
          subst hr6
          have hm_eq := denseCycle_inc_N_eq hk heven (b, 6) m hmN hvm
          exact ⟨⟨b.1 / 2, by omega⟩, hm_eq⟩
        · rintro ⟨p, rfl⟩
          refine ⟨by simp [N, NDenseCycle], by rw [denseCycle_marked_iff]; simp,
            (⟨2 * p.1, by omega⟩, 6), by change _ ∈ s(_, _); simp [denseUnmarkEnds, denseUnmarkPos], ?_⟩
          have hF := denseCycle_incEdgesIn_F hk heven (⟨2 * p.1, by omega⟩, 6)
          rw [hF, Finset.image_insert, Finset.image_singleton]
          have hp : cDenseCycleWitness k (Sum.inl (densePrevV hk (⟨2 * p.1, by omega⟩, 6))) = 0 := by
            simp [densePrevV, cDenseCycleWitness]
          have hc : cDenseCycleWitness k (Sum.inl (⟨2 * p.1, by omega⟩, 6)) = 1 := by
            simp [cDenseCycleWitness]
          rw [hp, hc]
          change 2 ≤ (({0, 1} : Finset (Fin 4)) ∩ triple013).card
          decide
      have heq : Finset.univ.filter (fun m => IsBadEdge G L N O (cDenseCycleWitness k) m) =
          Finset.univ.image (fun p : Fin (k / 2) => (Sum.inr (Sum.inr (p, 1)) : DenseCycleE k)) := by
        ext m; simp [hbadE_iff, eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun a b h => by injection h with h'; injection h' with h''; exact congrArg Prod.fst h'')]
      simp

end DenseCycle

end LocalListEdgeColouring
