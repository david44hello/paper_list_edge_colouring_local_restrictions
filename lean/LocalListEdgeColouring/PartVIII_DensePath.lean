-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalListEdgeColouring.PartVIII_Dense

import Mathlib.Tactic

@[expose] public section

namespace LocalListEdgeColouring

/-!
# Part VIII (Section 49): Proposition 49.3 (`z:prop:dense`) — Sharp `9k + 2` Hamilton Path Family

For every positive even `k`, constructs a connected simple graph on `9 * k + 2` vertices with
perfect matching `N`, complementary directed Hamilton path `F`, and 3-element lists from `Fin 4`,
having `3 * (k / 2)` active unmarked edges (with one inactive unmarked edge `UV` at the path ends),
where every proper list colouring has at least `k` bad ends and at least `k / 2` bad edges,
attained simultaneously.
-/

section DensePath

-- Dense path construction definitions are in `LocalListEdgeColouring.PaperDefs`.

/-- Unique matching edge incident to `v : DensePathV k`. -/
def densePathMatchOf {k : ℕ} (heven : k % 2 = 0) : DensePathV k → DensePathE k
  | Sum.inl _ => Sum.inr (Sum.inl ())
  | Sum.inr (b, r) =>
      match r.1 with
      | 0 => Sum.inr (Sum.inr (Sum.inr (⟨b.1 / 2, by omega⟩, 0)))
      | 1 => Sum.inr (Sum.inr (Sum.inl (b, 1)))
      | 2 => Sum.inr (Sum.inr (Sum.inl (b, 2)))
      | 3 => Sum.inr (Sum.inr (Sum.inr (⟨b.1 / 2, by omega⟩, 2)))
      | 4 => Sum.inr (Sum.inr (Sum.inl (b, 0)))
      | 5 => Sum.inr (Sum.inr (Sum.inl (b, 1)))
      | 6 => Sum.inr (Sum.inr (Sum.inr (⟨b.1 / 2, by omega⟩, 1)))
      | 7 => Sum.inr (Sum.inr (Sum.inl (b, 0)))
      | _ => Sum.inr (Sum.inr (Sum.inl (b, 2)))

/-- Arrival path edge at a block vertex `(b, r)`. -/
def densePathArr {k : ℕ} (b : Fin k) (r : Fin 9) : DensePathE k :=
  if h : 0 < r.1 then Sum.inl (Sum.inr (b, ⟨r.1 - 1, by omega⟩))
  else if h2 : 0 < b.1 then Sum.inl (Sum.inr (⟨b.1 - 1, by omega⟩, 8))
  else Sum.inl (Sum.inl ())

lemma densePathMatchOf_mem_N {k : ℕ} (heven : k % 2 = 0) (v : DensePathV k) :
    densePathMatchOf heven v ∈ NDensePath k := by
  rcases v with _ | ⟨b, r⟩
  · simp [densePathMatchOf, NDensePath]
  · fin_cases r <;> simp [densePathMatchOf, NDensePath]

lemma densePathMatchOf_inc {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) (v : DensePathV k) :
    (GDensePath hk heven).Inc v (densePathMatchOf heven v) := by
  rcases v with b | ⟨b, r⟩
  · cases b <;> simp [Multigraph.Inc, densePathMatchOf, GDensePath]
  · fin_cases r <;>
      simp only [Multigraph.Inc, densePathMatchOf, GDensePath, densePathMarkEnds, densePathUnmarkEnds,
        denseMarkEnds, denseUnmarkEnds, denseUnmarkPos, Sym2.mem_iff]
    all_goals try (left; rfl)
    all_goals try (right; rfl)
    · by_cases hpar : b.1 % 2 = 0
      · left; congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · right; congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · by_cases hpar : b.1 % 2 = 0
      · left; congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · right; congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · by_cases hpar : b.1 % 2 = 0
      · left; congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · right; congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl

lemma densePath_inc_N_eq {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) (v : DensePathV k) (e : DensePathE k)
    (heN : e ∈ NDensePath k) (hinc : (GDensePath hk heven).Inc v e) :
    e = densePathMatchOf heven v := by
  rcases e with _ | (⟨⟩ | (⟨b', t⟩ | ⟨p, t⟩))
  · simp [NDensePath] at heN
  · rcases v with b | ⟨b, r⟩
    · rfl
    · simp [Multigraph.Inc, GDensePath] at hinc
  · rcases v with _ | ⟨b, r⟩
    · fin_cases t <;> simp [Multigraph.Inc, GDensePath, densePathMarkEnds, denseMarkEnds] at hinc
    · simp only [Multigraph.Inc, GDensePath, densePathMarkEnds, Sym2.mem_iff] at hinc
      fin_cases t <;> simp only [denseMarkEnds, Sum.inr.injEq, Prod.mk.injEq] at hinc <;>
        rcases hinc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases v with _ | ⟨b, r⟩
    · fin_cases t <;> simp [Multigraph.Inc, GDensePath, densePathUnmarkEnds, denseUnmarkEnds] at hinc
    · simp only [Multigraph.Inc, GDensePath, densePathUnmarkEnds, denseUnmarkEnds, Sym2.mem_iff, Sum.inr.injEq, Prod.mk.injEq] at hinc
      fin_cases t <;> simp only [denseUnmarkPos] at hinc <;>
        rcases hinc with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
        (have hbv := congrArg Fin.val hb; dsimp at hbv;
         have hp : p = ⟨b.1 / 2, by omega⟩ := Fin.ext (by dsimp; omega);
         rw [hp]; rfl)

lemma densePath_pm {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    (GDensePath hk heven).IsPerfectMatching (NDensePath k) :=
  ⟨fun v e₁ e₂ h₁ h₂ i₁ i₂ => by rw [densePath_inc_N_eq hk heven v e₁ h₁ i₁, densePath_inc_N_eq hk heven v e₂ h₂ i₂],
   fun v => ⟨densePathMatchOf heven v, densePathMatchOf_mem_N heven v, densePathMatchOf_inc hk heven v⟩⟩

lemma densePath_incEdgesIn_F_U {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    (GDensePath hk heven).incEdgesIn (Finset.univ \ NDensePath k) (Sum.inl false) = {Sum.inl (Sum.inl ())} := by
  ext e; simp only [Multigraph.mem_incEdgesIn, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hnN, hinc⟩
    rcases e with (⟨⟩ | ⟨b, r⟩) | _
    · rfl
    · exfalso; simp only [Multigraph.Inc, GDensePath, densePathNextV, Sym2.mem_iff] at hinc
      by_cases hr : r.1 < 8 <;> simp only [hr, ↓reduceDIte] at hinc
      · simp at hinc
      · by_cases hb : b.1 + 1 < k <;> simp [hb] at hinc
    · simp [NDensePath] at hnN
  · rintro rfl; exact ⟨by simp [NDensePath], by simp [Multigraph.Inc, GDensePath]⟩

lemma densePath_incEdgesIn_F_V {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    (GDensePath hk heven).incEdgesIn (Finset.univ \ NDensePath k) (Sum.inl true) =
      {Sum.inl (Sum.inr (⟨k - 1, by omega⟩, 8))} := by
  ext e; simp only [Multigraph.mem_incEdgesIn, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hnN, hinc⟩
    rcases e with (⟨⟩ | ⟨b, r⟩) | _
    · simp [Multigraph.Inc, GDensePath] at hinc
    · simp only [Multigraph.Inc, GDensePath, densePathNextV, Sym2.mem_iff] at hinc
      by_cases hr : r.1 < 8
      · simp [hr] at hinc
      · simp only [hr, ↓reduceDIte] at hinc
        by_cases hb : b.1 + 1 < k
        · simp [hb] at hinc
        · congr 2; exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · simp [NDensePath] at hnN
  · rintro rfl
    refine ⟨by simp [NDensePath], ?_⟩
    simp only [Multigraph.Inc, GDensePath, densePathNextV, Sym2.mem_iff]
    right; simp [show ¬ (8 < 8) by omega, show ¬ (k - 1 + 1 < k) by omega]

lemma densePath_incEdgesIn_F_block {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) (b : Fin k) (r : Fin 9) :
    (GDensePath hk heven).incEdgesIn (Finset.univ \ NDensePath k) (Sum.inr (b, r)) =
      {densePathArr b r, Sum.inl (Sum.inr (b, r))} := by
  ext e
  simp only [Multigraph.mem_incEdgesIn, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hnN, hinc⟩
    rcases e with (⟨⟩ | ⟨b', r'⟩) | _
    · simp only [Multigraph.Inc, GDensePath, Sym2.mem_iff, Sum.inr.injEq, Prod.mk.injEq] at hinc
      rcases hinc with h | ⟨hb, hr⟩
      · simp at h
      · left; simp only [densePathArr]
        have hr0 : ¬ (0 < r.1) := by have := congrArg Fin.val hr; dsimp at this; omega
        have hb0 : ¬ (0 < b.1) := by have := congrArg Fin.val hb; dsimp at this; omega
        simp [hr0, hb0]
    · simp only [Multigraph.Inc, GDensePath, densePathNextV, Sym2.mem_iff] at hinc
      rcases hinc with h | h
      · right; injection h with h'; rw [h']
      · left; simp only [densePathArr]
        by_cases hr' : r'.1 < 8
        · simp only [hr', ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h
          have hrpos : 0 < r.1 := by have := congrArg Fin.val h.2; dsimp at this; omega
          simp only [hrpos, ↓reduceDIte]
          congr 2; exact Prod.ext h.1.symm (Fin.ext (by have := congrArg Fin.val h.2; dsimp at this ⊢; omega))
        · simp only [hr', ↓reduceDIte] at h
          by_cases hb' : b'.1 + 1 < k
          · simp only [hb', ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h
            have hr0 : ¬ (0 < r.1) := by have := congrArg Fin.val h.2; dsimp at this; omega
            have hbpos : 0 < b.1 := by have := congrArg Fin.val h.1; dsimp at this; omega
            simp only [hr0, hbpos, ↓reduceDIte]
            congr 2; exact Prod.ext (Fin.ext (by have := congrArg Fin.val h.1; dsimp at this ⊢; omega))
              (Fin.ext (by have := r'.2; dsimp; omega))
          · simp [hb'] at h
    · simp [NDensePath] at hnN
  · rintro (rfl | rfl)
    · simp only [densePathArr]
      by_cases hr : 0 < r.1
      · simp only [hr, ↓reduceDIte]; refine ⟨by simp [NDensePath], ?_⟩
        simp only [Multigraph.Inc, GDensePath, densePathNextV, Sym2.mem_iff]
        right; simp only [show r.1 - 1 < 8 by omega, ↓reduceDIte]
        congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      · by_cases hb : 0 < b.1
        · simp only [hr, hb, ↓reduceDIte]; refine ⟨by simp [NDensePath], ?_⟩
          simp only [Multigraph.Inc, GDensePath, densePathNextV, Sym2.mem_iff]
          right; simp only [show ¬ (8 < 8) by omega, show b.1 - 1 + 1 < k by omega, ↓reduceDIte]
          congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        · simp only [hr, hb, ↓reduceDIte]; refine ⟨by simp [NDensePath], ?_⟩
          simp only [Multigraph.Inc, GDensePath, Sym2.mem_iff]
          right; congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · exact ⟨by simp [NDensePath], by change _ ∈ s(_, _); simp [GDensePath]⟩

lemma densePath_deg_UV {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) (u : Bool) :
    (GDensePath hk heven).degree (Sum.inl u) = 2 := by
  have hinc : (GDensePath hk heven).incEdges (Sum.inl u) =
      (GDensePath hk heven).incEdgesIn (Finset.univ \ NDensePath k) (Sum.inl u) ∪ {Sum.inr (Sum.inl ())} := by
    ext e; simp only [Multigraph.mem_incEdges, Finset.mem_union, Multigraph.mem_incEdgesIn,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; by_cases heN : e ∈ NDensePath k
      · exact Or.inr (densePath_inc_N_eq hk heven (Sum.inl u) e heN h)
      · exact Or.inl ⟨heN, h⟩
    · rintro (⟨_, h⟩ | rfl); exact h; exact densePathMatchOf_inc hk heven (Sum.inl u)
  have hdisj : Disjoint ((GDensePath hk heven).incEdgesIn (Finset.univ \ NDensePath k) (Sum.inl u)) {Sum.inr (Sum.inl ())} := by
    rw [Finset.disjoint_singleton_right, Multigraph.mem_incEdgesIn]
    intro h; exact (Finset.mem_sdiff.mp h.1).2 (by simp [NDensePath])
  unfold Multigraph.degree
  rw [hinc, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  cases u
  · rw [densePath_incEdgesIn_F_U, Finset.card_singleton]
  · rw [densePath_incEdgesIn_F_V, Finset.card_singleton]

lemma densePath_degF_block {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) (b : Fin k) (r : Fin 9) :
    (GDensePath hk heven).degreeIn (Finset.univ \ NDensePath k) (Sum.inr (b, r)) = 2 := by
  unfold Multigraph.degreeIn
  rw [densePath_incEdgesIn_F_block hk heven b r, Finset.card_pair]
  simp only [densePathArr]
  by_cases hr : 0 < r.1
  · simp only [hr, ↓reduceDIte]; intro h; injection h with h'; injection h' with h''
    have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h''; dsimp at this; omega
  · by_cases hb : 0 < b.1
    · simp only [hr, hb, ↓reduceDIte]; intro h; injection h with h'; injection h' with h''
      have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h''; dsimp at this; omega
    · simp [hr, hb]

lemma densePath_deg_block {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) (b : Fin k) (r : Fin 9) :
    (GDensePath hk heven).degree (Sum.inr (b, r)) = 3 := by
  have hinc : (GDensePath hk heven).incEdges (Sum.inr (b, r)) =
      (GDensePath hk heven).incEdgesIn (Finset.univ \ NDensePath k) (Sum.inr (b, r)) ∪
        {densePathMatchOf heven (Sum.inr (b, r))} := by
    ext e; simp only [Multigraph.mem_incEdges, Finset.mem_union, Multigraph.mem_incEdgesIn,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; by_cases heN : e ∈ NDensePath k
      · exact Or.inr (densePath_inc_N_eq hk heven (Sum.inr (b, r)) e heN h)
      · exact Or.inl ⟨heN, h⟩
    · rintro (⟨_, h⟩ | rfl); exact h; exact densePathMatchOf_inc hk heven (Sum.inr (b, r))
  have hdisj : Disjoint ((GDensePath hk heven).incEdgesIn (Finset.univ \ NDensePath k) (Sum.inr (b, r)))
      {densePathMatchOf heven (Sum.inr (b, r))} := by
    rw [Finset.disjoint_singleton_right, Multigraph.mem_incEdgesIn]
    intro h; exact (Finset.mem_sdiff.mp h.1).2 (densePathMatchOf_mem_N heven _)
  unfold Multigraph.degree
  rw [hinc, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  have h2 := densePath_degF_block hk heven b r
  unfold Multigraph.degreeIn at h2; omega

lemma densePath_simple {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    (GDensePath hk heven).IsSimple := by
  have hk2 : 2 ≤ k := by omega
  intro e₁ e₂ hend
  -- Note: `Sum.inl (Sum.inl ())` joins `U` to `(0,0)`.
  -- `Sum.inr (Sum.inl ())` joins `U` to `V`.
  -- `Sum.inl (Sum.inr (b,r))` joins `(b,r)` to `(b,r+1)` / `(b+1,0)` / `V`.
  -- `Sum.inr (Sum.inr (Sum.inl (b,t)))` joins `(b,4)-(b,7)`, `(b,1)-(b,5)`, `(b,2)-(b,8)`.
  -- `Sum.inr (Sum.inr (Sum.inr (p,t)))` joins `(2p, r)-(2p+1, r)`.
  rcases e₁ with (⟨⟩ | ⟨b₁, r₁⟩) | (⟨⟩ | (⟨b₁, t₁⟩ | ⟨p₁, t₁⟩)) <;>
    rcases e₂ with (⟨⟩ | ⟨b₂, r₂⟩) | (⟨⟩ | (⟨b₂, t₂⟩ | ⟨p₂, t₂⟩))
  -- 1. `U-(0,0)` vs all 5
  · rfl
  · exfalso; simp only [GDensePath, densePathNextV, Sym2.eq_iff] at hend
    by_cases hr2 : r₂.1 < 8 <;> simp only [hr2, ↓reduceDIte] at hend
    · rcases hend with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    · by_cases hb2 : b₂.1 + 1 < k <;> simp only [hb2, ↓reduceDIte] at hend <;>
        (rcases hend with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h)
  · exfalso; simp [GDensePath, Sym2.eq_iff] at hend
  · exfalso; fin_cases t₂ <;>
      simp only [GDensePath, densePathMarkEnds, denseMarkEnds, Sym2.eq_iff] at hend <;>
      rcases hend with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  · exfalso; fin_cases t₂ <;>
      simp only [GDensePath, densePathUnmarkEnds, denseUnmarkEnds, Sym2.eq_iff] at hend <;>
      rcases hend with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  -- 2. `inl (inr (b1, r1))` vs all 5
  · exfalso; simp only [GDensePath, densePathNextV, Sym2.eq_iff] at hend
    by_cases hr1 : r₁.1 < 8 <;> simp only [hr1, ↓reduceDIte] at hend
    · rcases hend with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
    · by_cases hb1 : b₁.1 + 1 < k <;> simp only [hb1, ↓reduceDIte] at hend <;>
        (rcases hend with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h)
  · simp only [GDensePath, densePathNextV, Sym2.eq_iff] at hend
    by_cases hr1 : r₁.1 < 8 <;> by_cases hr2 : r₂.1 < 8 <;> simp only [hr1, hr2, ↓reduceDIte] at hend
    · rcases hend with ⟨h1, _⟩ | ⟨h1, h2⟩
      · injection h1 with h'; rw [h']
      · exfalso; injection h1 with h1'; injection h2 with h2'
        have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega
    · exfalso; by_cases hb2 : b₂.1 + 1 < k <;> simp only [hb2, ↓reduceDIte] at hend
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (injection h1 with h1'; injection h2 with h2';
           have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
      · rcases hend with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp at *
    · exfalso; by_cases hb1 : b₁.1 + 1 < k <;> simp only [hb1, ↓reduceDIte] at hend
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (injection h1 with h1'; injection h2 with h2';
           have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
      · rcases hend with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at *
    · by_cases hb1 : b₁.1 + 1 < k <;> by_cases hb2 : b₂.1 + 1 < k <;> simp only [hb1, hb2, ↓reduceDIte] at hend
      · rcases hend with ⟨h1, _⟩ | ⟨h1, _⟩
        · injection h1 with h'; rw [h']
        · exfalso; injection h1 with h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; dsimp at *; omega
      · exfalso; rcases hend with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp at *
      · exfalso; rcases hend with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at *
      · rcases hend with ⟨h1, _⟩ | ⟨h1, _⟩
        · injection h1 with h'; rw [h']
        · simp at h1
  · exfalso; simp only [GDensePath, densePathNextV, Sym2.eq_iff] at hend
    by_cases hr1 : r₁.1 < 8 <;> simp only [hr1, ↓reduceDIte] at hend
    · rcases hend with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
    · by_cases hb1 : b₁.1 + 1 < k <;> simp only [hb1, ↓reduceDIte] at hend <;>
        (rcases hend with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h)
  · exfalso; simp only [GDensePath, densePathNextV, densePathMarkEnds, Sym2.eq_iff] at hend
    by_cases hr1 : r₁.1 < 8 <;> simp only [hr1, ↓reduceDIte] at hend
    · fin_cases t₂ <;> simp only [denseMarkEnds] at hend <;>
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (injection h1 with h1'; injection h2 with h2';
         have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
    · by_cases hb1 : b₁.1 + 1 < k <;> simp only [hb1, ↓reduceDIte] at hend <;>
        fin_cases t₂ <;> simp only [denseMarkEnds] at hend
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (injection h1 with h1'; injection h2 with h2';
           have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (injection h1 with h1'; injection h2 with h2';
           have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (injection h1 with h1'; injection h2 with h2';
           have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
      · rcases hend with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2
      · rcases hend with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2
      · rcases hend with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2
  · exfalso; simp only [GDensePath, densePathNextV, densePathUnmarkEnds, denseUnmarkEnds, Sym2.eq_iff] at hend
    by_cases hr1 : r₁.1 < 8 <;> simp only [hr1, ↓reduceDIte] at hend
    · fin_cases t₂ <;> simp only [denseUnmarkPos] at hend <;>
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (injection h1 with h1'; injection h2 with h2';
         have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
    · by_cases hb1 : b₁.1 + 1 < k <;> simp only [hb1, ↓reduceDIte] at hend <;>
        fin_cases t₂ <;> simp only [denseUnmarkPos] at hend
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (injection h1 with h1'; injection h2 with h2';
           have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (injection h1 with h1'; injection h2 with h2';
           have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (injection h1 with h1'; injection h2 with h2';
           have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
      · rcases hend with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2
      · rcases hend with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2
      · rcases hend with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2
  -- 3. `U-V` vs all 5
  · exfalso; simp [GDensePath, Sym2.eq_iff] at hend
  · exfalso; simp only [GDensePath, densePathNextV, Sym2.eq_iff] at hend
    by_cases hr2 : r₂.1 < 8 <;> simp only [hr2, ↓reduceDIte] at hend
    · rcases hend with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    · by_cases hb2 : b₂.1 + 1 < k <;> simp only [hb2, ↓reduceDIte] at hend <;>
        (rcases hend with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h)
  · rfl
  · exfalso; fin_cases t₂ <;>
      simp only [GDensePath, densePathMarkEnds, denseMarkEnds, Sym2.eq_iff] at hend <;>
      rcases hend with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  · exfalso; fin_cases t₂ <;>
      simp only [GDensePath, densePathUnmarkEnds, denseUnmarkEnds, Sym2.eq_iff] at hend <;>
      rcases hend with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  -- 4. marked `(b1, t1)` vs all 5
  · exfalso; fin_cases t₁ <;> simp [GDensePath, densePathMarkEnds, denseMarkEnds, Sym2.eq_iff] at hend
  · exfalso; simp only [GDensePath, densePathNextV, densePathMarkEnds, Sym2.eq_iff] at hend
    by_cases hr2 : r₂.1 < 8 <;> simp only [hr2, ↓reduceDIte] at hend
    · fin_cases t₁ <;> simp only [denseMarkEnds] at hend <;>
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (injection h1 with h1'; injection h2 with h2';
         have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
    · by_cases hb2 : b₂.1 + 1 < k <;> simp only [hb2, ↓reduceDIte] at hend <;>
        fin_cases t₁ <;> simp only [denseMarkEnds] at hend
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (injection h1 with h1'; injection h2 with h2';
           have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (injection h1 with h1'; injection h2 with h2';
           have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (injection h1 with h1'; injection h2 with h2';
           have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
      · rcases hend with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp at *
      · rcases hend with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp at *
      · rcases hend with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp at *
  · exfalso; fin_cases t₁ <;> simp [GDensePath, densePathMarkEnds, denseMarkEnds, Sym2.eq_iff] at hend
  · simp only [GDensePath, densePathMarkEnds, Sym2.eq_iff] at hend
    fin_cases t₁ <;> fin_cases t₂ <;> simp only [denseMarkEnds, Sum.inr.injEq, Prod.mk.injEq] at hend <;>
      rcases hend with ⟨⟨h1, h2⟩, ⟨_, _⟩⟩ | ⟨⟨h1, h2⟩, ⟨_, _⟩⟩ <;>
      first | (exfalso; have := congrArg Fin.val h2; dsimp at *; omega) | (rw [h1])
  · exfalso; simp only [GDensePath, densePathMarkEnds, densePathUnmarkEnds, denseUnmarkEnds, Sym2.eq_iff] at hend
    fin_cases t₁ <;> fin_cases t₂ <;> simp only [denseMarkEnds, denseUnmarkPos, Sum.inr.injEq, Prod.mk.injEq] at hend <;>
      rcases hend with ⟨⟨_, h1⟩, ⟨_, _⟩⟩ | ⟨⟨_, h1⟩, ⟨_, _⟩⟩ <;>
      (have := congrArg Fin.val h1; dsimp at *; omega)
  -- 5. unmarked `(p1, t1)` vs all 5
  · exfalso; fin_cases t₁ <;> simp [GDensePath, densePathUnmarkEnds, denseUnmarkEnds, Sym2.eq_iff] at hend
  · exfalso; simp only [GDensePath, densePathNextV, densePathUnmarkEnds, denseUnmarkEnds, Sym2.eq_iff] at hend
    by_cases hr2 : r₂.1 < 8 <;> simp only [hr2, ↓reduceDIte] at hend
    · fin_cases t₁ <;> simp only [denseUnmarkPos] at hend <;>
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (injection h1 with h1'; injection h2 with h2';
         have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
    · by_cases hb2 : b₂.1 + 1 < k <;> simp only [hb2, ↓reduceDIte] at hend <;>
        fin_cases t₁ <;> simp only [denseUnmarkPos] at hend
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (injection h1 with h1'; injection h2 with h2';
           have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (injection h1 with h1'; injection h2 with h2';
           have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (injection h1 with h1'; injection h2 with h2';
           have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h1'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h2'; dsimp at *; omega)
      · rcases hend with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp at *
      · rcases hend with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp at *
      · rcases hend with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp at *
  · exfalso; fin_cases t₁ <;> simp [GDensePath, densePathUnmarkEnds, denseUnmarkEnds, Sym2.eq_iff] at hend
  · exfalso; simp only [GDensePath, densePathMarkEnds, densePathUnmarkEnds, denseUnmarkEnds, Sym2.eq_iff] at hend
    fin_cases t₁ <;> fin_cases t₂ <;> simp only [denseMarkEnds, denseUnmarkPos, Sum.inr.injEq, Prod.mk.injEq] at hend <;>
      rcases hend with ⟨⟨_, h1⟩, ⟨_, _⟩⟩ | ⟨⟨_, h1⟩, ⟨_, _⟩⟩ <;>
      (have := congrArg Fin.val h1; dsimp at *; omega)
  · simp only [GDensePath, densePathUnmarkEnds, denseUnmarkEnds, Sym2.eq_iff] at hend
    fin_cases t₁ <;> fin_cases t₂ <;> simp only [denseUnmarkPos, Sum.inr.injEq, Prod.mk.injEq] at hend <;>
      rcases hend with ⟨⟨h1, h2⟩, ⟨_, _⟩⟩ | ⟨⟨h1, h2⟩, ⟨_, _⟩⟩
    all_goals try (exfalso; have := congrArg Fin.val h2; dsimp at *; omega)
    all_goals try (have hp : p₁ = p₂ := Fin.ext (by have := congrArg Fin.val h1; dsimp at *; omega); rw [hp])
    all_goals (exfalso; have := congrArg Fin.val h1; dsimp at *; omega)

lemma densePath_connected {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    (GDensePath hk heven).IsConnected := by
  have hfromU_block : ∀ n (hn : n < 9 * k),
      (GDensePath hk heven).ReachableIn Finset.univ (Sum.inl false)
        (Sum.inr (⟨n / 9, by omega⟩, ⟨n % 9, Nat.mod_lt _ (by decide)⟩)) := by
    intro n; induction n with
    | zero =>
        intro _
        exact Relation.ReflTransGen.single ⟨Sum.inl (Sum.inl ()), Finset.mem_univ _, rfl⟩
    | succ m ihm =>
        intro hm
        apply (ihm (by omega)).tail
        refine ⟨Sum.inl (Sum.inr (⟨m / 9, by omega⟩, ⟨m % 9, Nat.mod_lt _ (by decide)⟩)), Finset.mem_univ _, ?_⟩
        simp only [GDensePath, densePathNextV]
        by_cases hr : m % 9 < 8
        · simp only [hr, ↓reduceDIte]
          congr 1; apply congrArg Sum.inr; ext <;> dsimp <;> omega
        · simp only [hr, ↓reduceDIte, show m / 9 + 1 < k by omega]
          congr 1; apply congrArg Sum.inr; ext <;> dsimp <;> omega
  have hfromU : ∀ u : DensePathV k, (GDensePath hk heven).ReachableIn Finset.univ (Sum.inl false) u := by
    intro u; rcases u with b | ⟨b, r⟩
    · cases b
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨Sum.inr (Sum.inl ()), Finset.mem_univ _, rfl⟩
    · have h := hfromU_block (9 * b.1 + r.1) (by omega)
      have h1 : (9 * b.1 + r.1) / 9 = b.1 := by omega
      have h2 : (9 * b.1 + r.1) % 9 = r.1 := by omega
      simpa [h1, h2] using h
  intro u v
  exact (Multigraph.reachableIn_symm (hfromU u)).trans (hfromU v)

lemma densePath_marked_iff {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) (e : DensePathE k) :
    IsMarkedEdge (GDensePath hk heven) (LDensePath k) (NDensePath k) (ODensePath hk heven) e ↔
    ∃ b t, e = Sum.inr (Sum.inr (Sum.inl (b, t))) := by
  constructor
  · rintro ⟨heN, v, e', hve, hdeg2, he'F, hdir, hLeq⟩
    rcases e with _ | (⟨⟩ | (⟨b, t⟩ | ⟨p, t⟩))
    · simp [NDensePath] at heN
    · exfalso
      -- `Sum.inr (Sum.inl ())` only meets `U, V`, which have degree 1 in `F`, contradicting `hdeg2`!
      simp only [Multigraph.Inc, GDensePath, Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · have h1 : (GDensePath hk heven).degreeIn (Finset.univ \ NDensePath k) (Sum.inl false) = 1 := by
          unfold Multigraph.degreeIn; rw [densePath_incEdgesIn_F_U]; simp
        omega
      · have h1 : (GDensePath hk heven).degreeIn (Finset.univ \ NDensePath k) (Sum.inl true) = 1 := by
          unfold Multigraph.degreeIn; rw [densePath_incEdgesIn_F_V]; simp
        omega
    · exact ⟨b, t, rfl⟩
    · exfalso
      rcases e' with (⟨⟩ | ⟨b', r'⟩) | _
      · simp only [ODensePath] at hdir; subst hdir
        simp [Multigraph.Inc, GDensePath, densePathUnmarkEnds, denseUnmarkEnds] at hve
      · simp only [ODensePath] at hdir; subst hdir
        have heq := densePath_inc_N_eq hk heven (Sum.inr (b', r')) _ heN hve
        fin_cases r' <;> simp [densePathMatchOf] at heq
        · rcases heq with ⟨_, rfl⟩; simp [LDensePath, triple023, triple012] at hLeq; exact absurd hLeq (by decide)
        · rcases heq with ⟨_, rfl⟩; simp [LDensePath, triple123, triple012] at hLeq; exact absurd hLeq (by decide)
        · rcases heq with ⟨_, rfl⟩; simp [LDensePath, triple013, triple012] at hLeq; exact absurd hLeq (by decide)
      · simp [NDensePath] at he'F
  · rintro ⟨b, t, rfl⟩
    refine ⟨by simp [NDensePath], ?_⟩
    fin_cases t
    · exact ⟨Sum.inr (b, 4), Sum.inl (Sum.inr (b, 4)), by simp [Multigraph.Inc, GDensePath, densePathMarkEnds, denseMarkEnds],
        densePath_degF_block hk heven _ _, by simp [NDensePath], rfl, by simp [LDensePath]⟩
    · exact ⟨Sum.inr (b, 1), Sum.inl (Sum.inr (b, 1)), by simp [Multigraph.Inc, GDensePath, densePathMarkEnds, denseMarkEnds],
        densePath_degF_block hk heven _ _, by simp [NDensePath], rfl, by simp [LDensePath]⟩
    · exact ⟨Sum.inr (b, 2), Sum.inl (Sum.inr (b, 2)), by simp [Multigraph.Inc, GDensePath, densePathMarkEnds, denseMarkEnds],
        densePath_degF_block hk heven _ _, by simp [NDensePath], rfl, by simp [LDensePath]⟩

lemma densePath_active_iff {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) (m : DensePathE k) :
    IsActiveUnmarked (GDensePath hk heven) (LDensePath k) (NDensePath k) (ODensePath hk heven) m ↔
    ∃ p t, m = Sum.inr (Sum.inr (Sum.inr (p, t))) := by
  constructor
  · rintro ⟨hmN, hunm, v, hvm, hdeg3⟩
    rcases m with _ | (⟨⟩ | (⟨b, t⟩ | ⟨p, t⟩))
    · simp [NDensePath] at hmN
    · exfalso; simp only [Multigraph.Inc, GDensePath, Sym2.mem_iff] at hvm
      rcases hvm with rfl | rfl
      · have := densePath_deg_UV hk heven false; omega
      · have := densePath_deg_UV hk heven true; omega
    · exact absurd ⟨b, t, rfl⟩ (fun h => hunm ((densePath_marked_iff hk heven _).mpr h))
    · exact ⟨p, t, rfl⟩
  · rintro ⟨p, t, rfl⟩
    refine ⟨by simp [NDensePath], by rw [densePath_marked_iff]; simp,
      Sum.inr (⟨2 * p.1, by omega⟩, denseUnmarkPos t),
      by simp [Multigraph.Inc, GDensePath, densePathUnmarkEnds, denseUnmarkEnds],
      densePath_deg_block hk heven _ _⟩

lemma densePath_block_has_bad_end {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0)
    (c : DensePathE k → Fin 4) (hc : (GDensePath hk heven).IsProperListColoring (LDensePath k) c)
    (b : Fin k) :
    ∃ r : Fin 9, (r = 0 ∨ r = 3 ∨ r = 6) ∧
      IsBadEnd (GDensePath hk heven) (LDensePath k) (NDensePath k) (ODensePath hk heven) c (Sum.inr (b, r)) := by
  rcases hc with ⟨hcL, hcP⟩
  by_contra hno; push Not at hno
  let G := GDensePath hk heven
  let F := Finset.univ \ NDensePath k
  have hnot_bad : ∀ r : Fin 9, (r = 0 ∨ r = 3 ∨ r = 6) →
      ¬ (2 ≤ ((G.incEdgesIn F (Sum.inr (b, r))).image c ∩ LDensePath k (densePathMatchOf heven (Sum.inr (b, r)))).card) := by
    intro r hr h2
    apply hno r hr
    refine ⟨densePathMatchOf heven (Sum.inr (b, r)), densePathMatchOf_mem_N heven _, ?_, densePathMatchOf_inc hk heven _, h2⟩
    rw [densePath_marked_iff]; rcases hr with rfl | rfl | rfl <;> simp [densePathMatchOf]
  have harr0_memF : densePathArr b 0 ∈ G.incEdgesIn F (Sum.inr (b, 0)) := by
    rw [densePath_incEdgesIn_F_block]; simp
  have harr0_L : LDensePath k (densePathArr b 0) = triple023 := by
    simp only [densePathArr]
    by_cases hb : 0 < b.1
    · simp [hb, LDensePath, show b.1 - 1 + 1 < k by omega]
    · simp [hb, LDensePath]
  have harr0_ne : densePathArr b 0 ≠ Sum.inl (Sum.inr (b, 0)) := by
    simp only [densePathArr]; by_cases hb : 0 < b.1
    · simp only [show ¬ (0 < (0 : Fin 9).1) by decide, hb, ↓reduceDIte]
      intro h; injection h with h'; injection h' with h''; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h''; dsimp at this; omega
    · simp [hb]
  have hc_p1B1 : c (Sum.inl (Sum.inr (b, 0))) = 1 := by
    have hmem : c (Sum.inl (Sum.inr (b, 0))) ∈ triple012 := by simpa [LDensePath] using hcL (Sum.inl (Sum.inr (b, 0)))
    have harr : c (densePathArr b 0) ∈ triple023 := by rw [← harr0_L]; exact hcL (densePathArr b 0)
    have hne : c (densePathArr b 0) ≠ c (Sum.inl (Sum.inr (b, 0))) :=
      hcP (Sum.inr (b, 0)) _ _ harr0_ne (Multigraph.mem_incEdgesIn.mp harr0_memF).2
        (by change _ ∈ s(_, _); simp [G, GDensePath])
    by_contra hne1
    have hmem023 : c (Sum.inl (Sum.inr (b, 0))) ∈ triple023 := by
      generalize hx : c (Sum.inl (Sum.inr (b, 0))) = x at hmem hne1 ⊢
      fin_cases x <;> simp_all [triple012, triple023]
    have hLm : LDensePath k (densePathMatchOf heven (Sum.inr (b, 0))) = triple023 := rfl
    exact hnot_bad 0 (Or.inl rfl) (hLm.symm ▸ two_colors_of_mem_both G F c (Sum.inr (b, 0)) triple023
      (densePathArr b 0) (Sum.inl (Sum.inr (b, 0))) (Multigraph.mem_incEdgesIn.mp harr0_memF).1 (by simp [F, NDensePath])
      (Multigraph.mem_incEdgesIn.mp harr0_memF).2 (by change _ ∈ s(_, _); simp [G, GDensePath]) hne harr hmem023)
  have hc_p2A2 : c (Sum.inl (Sum.inr (b, 6))) = 2 := by
    have hmem : c (Sum.inl (Sum.inr (b, 6))) ∈ triple012 := by simpa [LDensePath] using hcL (Sum.inl (Sum.inr (b, 6)))
    have harr : c (Sum.inl (Sum.inr (b, 5))) ∈ triple013 := by simpa [LDensePath] using hcL (Sum.inl (Sum.inr (b, 5)))
    have hinc5 : G.Inc (Sum.inr (b, 6)) (Sum.inl (Sum.inr (b, 5))) := by
      change _ ∈ s(_, densePathNextV hk (b, 5)); simp [densePathNextV]
    have hne : c (Sum.inl (Sum.inr (b, 5))) ≠ c (Sum.inl (Sum.inr (b, 6))) :=
      hcP (Sum.inr (b, 6)) _ _ (by simp) hinc5 (by change _ ∈ s(_, _); simp [G, GDensePath])
    by_contra hne2
    have hmem013 : c (Sum.inl (Sum.inr (b, 6))) ∈ triple013 := by
      generalize hx : c (Sum.inl (Sum.inr (b, 6))) = x at hmem hne2 ⊢
      fin_cases x <;> simp_all [triple012, triple013]
    have hLm : LDensePath k (densePathMatchOf heven (Sum.inr (b, 6))) = triple013 := rfl
    exact hnot_bad 6 (Or.inr (Or.inr rfl)) (hLm.symm ▸ two_colors_of_mem_both G F c (Sum.inr (b, 6)) triple013
      (Sum.inl (Sum.inr (b, 5))) (Sum.inl (Sum.inr (b, 6))) (by simp [F, NDensePath]) (by simp [F, NDensePath])
      hinc5 (by change _ ∈ s(_, _); simp [G, GDensePath]) hne harr hmem013)
  have hc_q0 : c (Sum.inl (Sum.inr (b, 2))) = 0 ∨ c (Sum.inl (Sum.inr (b, 3))) = 0 := by
    by_contra hno0; push Not at hno0
    have h2 : c (Sum.inl (Sum.inr (b, 2))) ∈ triple123 := by
      have hm : c (Sum.inl (Sum.inr (b, 2))) ∈ triple012 := by simpa [LDensePath] using hcL (Sum.inl (Sum.inr (b, 2)))
      have hn0 := hno0.1
      generalize hx : c (Sum.inl (Sum.inr (b, 2))) = x at hm hn0 ⊢
      fin_cases x <;> simp_all [triple123]
    have h3 : c (Sum.inl (Sum.inr (b, 3))) ∈ triple123 := by
      have hm : c (Sum.inl (Sum.inr (b, 3))) ∈ triple012 := by simpa [LDensePath] using hcL (Sum.inl (Sum.inr (b, 3)))
      have hn0 := hno0.2
      generalize hx : c (Sum.inl (Sum.inr (b, 3))) = x at hm hn0 ⊢
      fin_cases x <;> simp_all [triple123]
    have hinc2 : G.Inc (Sum.inr (b, 3)) (Sum.inl (Sum.inr (b, 2))) := by
      change _ ∈ s(_, densePathNextV hk (b, 2)); simp [densePathNextV]
    have hne : c (Sum.inl (Sum.inr (b, 2))) ≠ c (Sum.inl (Sum.inr (b, 3))) :=
      hcP (Sum.inr (b, 3)) _ _ (by simp) hinc2 (by change _ ∈ s(_, _); simp [G, GDensePath])
    have hLm : LDensePath k (densePathMatchOf heven (Sum.inr (b, 3))) = triple123 := rfl
    exact hnot_bad 3 (Or.inr (Or.inl rfl)) (hLm.symm ▸ two_colors_of_mem_both G F c (Sum.inr (b, 3)) triple123
      (Sum.inl (Sum.inr (b, 2))) (Sum.inl (Sum.inr (b, 3))) (by simp [F, NDensePath]) (by simp [F, NDensePath])
      hinc2 (by change _ ∈ s(_, _); simp [G, GDensePath]) hne h2 h3)
  have hnot3 : ∀ e : DensePathE k, LDensePath k e = triple012 → c e ≠ 3 := by
    intro e he h3; have := hcL e; rw [he, h3] at this; simp [triple012] at this
  exact block_triangle_obstruction
    (c (Sum.inr (Sum.inr (Sum.inl (b, 0))))) (c (Sum.inr (Sum.inr (Sum.inl (b, 1))))) (c (Sum.inr (Sum.inr (Sum.inl (b, 2)))))
    (c (Sum.inl (Sum.inr (b, 0)))) (c (Sum.inl (Sum.inr (b, 1)))) (c (Sum.inl (Sum.inr (b, 2)))) (c (Sum.inl (Sum.inr (b, 3))))
    (c (Sum.inl (Sum.inr (b, 4)))) (c (Sum.inl (Sum.inr (b, 6)))) (c (Sum.inl (Sum.inr (b, 7))))
    (hnot3 _ (by simp [LDensePath])) (hnot3 _ (by simp [LDensePath])) (hnot3 _ (by simp [LDensePath]))
    (hnot3 _ (by simp [LDensePath])) (hnot3 _ (by simp [LDensePath])) (hnot3 _ (by simp [LDensePath]))
    (hnot3 _ (by simp [LDensePath])) (hnot3 _ (by simp [LDensePath]))
    hc_p1B1 hc_p2A2
    (hcP (Sum.inr (b, 1)) _ _ (by simp) (by change _ ∈ s(_, densePathNextV hk (b, 0)); simp [densePathNextV]) (by change _ ∈ s(_, _); simp [G, GDensePath]))
    (hcP (Sum.inr (b, 1)) _ _ (by simp) (by change _ ∈ s(_, densePathNextV hk (b, 0)); simp [densePathNextV]) (by change _ ∈ s(_, _); simp [G, GDensePath, densePathMarkEnds, denseMarkEnds]))
    (hcP (Sum.inr (b, 1)) _ _ (by simp) (by change _ ∈ s(_, _); simp [G, GDensePath]) (by change _ ∈ s(_, _); simp [G, GDensePath, densePathMarkEnds, denseMarkEnds]))
    (hcP (Sum.inr (b, 2)) _ _ (by simp) (by change _ ∈ s(_, densePathNextV hk (b, 1)); simp [densePathNextV]) (by change _ ∈ s(_, _); simp [G, GDensePath]))
    (hcP (Sum.inr (b, 2)) _ _ (by simp) (by change _ ∈ s(_, densePathNextV hk (b, 1)); simp [densePathNextV]) (by change _ ∈ s(_, _); simp [G, GDensePath, densePathMarkEnds, denseMarkEnds]))
    (hcP (Sum.inr (b, 2)) _ _ (by simp) (by change _ ∈ s(_, _); simp [G, GDensePath]) (by change _ ∈ s(_, _); simp [G, GDensePath, densePathMarkEnds, denseMarkEnds]))
    (hcP (Sum.inr (b, 3)) _ _ (by simp) (by change _ ∈ s(_, densePathNextV hk (b, 2)); simp [densePathNextV]) (by change _ ∈ s(_, _); simp [G, GDensePath]))
    (hcP (Sum.inr (b, 4)) _ _ (by simp) (by change _ ∈ s(_, densePathNextV hk (b, 3)); simp [densePathNextV]) (by change _ ∈ s(_, _); simp [G, GDensePath]))
    (hcP (Sum.inr (b, 4)) _ _ (by simp) (by change _ ∈ s(_, densePathNextV hk (b, 3)); simp [densePathNextV]) (by change _ ∈ s(_, _); simp [G, GDensePath, densePathMarkEnds, denseMarkEnds]))
    (hcP (Sum.inr (b, 4)) _ _ (by simp) (by change _ ∈ s(_, _); simp [G, GDensePath]) (by change _ ∈ s(_, _); simp [G, GDensePath, densePathMarkEnds, denseMarkEnds]))
    (hcP (Sum.inr (b, 5)) _ _ (by simp) (by change _ ∈ s(_, densePathNextV hk (b, 4)); simp [densePathNextV]) (by change _ ∈ s(_, _); simp [G, GDensePath, densePathMarkEnds, denseMarkEnds]))
    (hcP (Sum.inr (b, 7)) _ _ (by simp) (by change _ ∈ s(_, densePathNextV hk (b, 6)); simp [densePathNextV]) (by change _ ∈ s(_, _); simp [G, GDensePath]))
    (hcP (Sum.inr (b, 7)) _ _ (by simp) (by change _ ∈ s(_, densePathNextV hk (b, 6)); simp [densePathNextV]) (by change _ ∈ s(_, _); simp [G, GDensePath, densePathMarkEnds, denseMarkEnds]))
    (hcP (Sum.inr (b, 7)) _ _ (by simp) (by change _ ∈ s(_, _); simp [G, GDensePath]) (by change _ ∈ s(_, _); simp [G, GDensePath, densePathMarkEnds, denseMarkEnds]))
    (hcP (Sum.inr (b, 8)) _ _ (by simp) (by change _ ∈ s(_, densePathNextV hk (b, 7)); simp [densePathNextV]) (by change _ ∈ s(_, _); simp [G, GDensePath, densePathMarkEnds, denseMarkEnds]))
    hc_q0

lemma densePath_witness_proper {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    (GDensePath hk heven).IsProperListColoring (LDensePath k) (cDensePathWitness k) := by
  refine ⟨?_, ?_⟩
  · intro e
    rcases e with (⟨⟩ | ⟨b, r⟩) | (⟨⟩ | (⟨b, t⟩ | ⟨p, t⟩))
    · simp [cDensePathWitness, LDensePath, triple023]
    · fin_cases r <;> simp [cDensePathWitness, LDensePath, triple012, triple013, triple023]
      by_cases hb : b.1 + 1 < k <;> simp [hb]
    · simp [cDensePathWitness, LDensePath, triple012]
    · fin_cases t <;> simp [cDensePathWitness, LDensePath, triple012]
    · fin_cases t <;> simp [cDensePathWitness, LDensePath, triple023, triple013, triple123]
  · intro v e₁ e₂ hne h₁ h₂
    rcases v with u | ⟨b, r⟩
    · cases u
      · have hmem : ∀ e, (GDensePath hk heven).Inc (Sum.inl false) e →
            e = Sum.inl (Sum.inl ()) ∨ e = Sum.inr (Sum.inl ()) := by
          intro e hinc
          by_cases heN : e ∈ NDensePath k
          · exact Or.inr (densePath_inc_N_eq hk heven (Sum.inl false) e heN hinc)
          · left; have hF := densePath_incEdgesIn_F_U hk heven
            have hm : e ∈ (GDensePath hk heven).incEdgesIn (Finset.univ \ NDensePath k) (Sum.inl false) :=
              Multigraph.mem_incEdgesIn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heN⟩, hinc⟩
            rw [hF, Finset.mem_singleton] at hm; exact hm
        rcases hmem e₁ h₁ with rfl | rfl <;> rcases hmem e₂ h₂ with rfl | rfl <;>
          first | exact absurd rfl hne | simp [cDensePathWitness]
      · have hmem : ∀ e, (GDensePath hk heven).Inc (Sum.inl true) e →
            e = Sum.inl (Sum.inr (⟨k - 1, by omega⟩, 8)) ∨ e = Sum.inr (Sum.inl ()) := by
          intro e hinc
          by_cases heN : e ∈ NDensePath k
          · exact Or.inr (densePath_inc_N_eq hk heven (Sum.inl true) e heN hinc)
          · left; have hF := densePath_incEdgesIn_F_V hk heven
            have hm : e ∈ (GDensePath hk heven).incEdgesIn (Finset.univ \ NDensePath k) (Sum.inl true) :=
              Multigraph.mem_incEdgesIn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heN⟩, hinc⟩
            rw [hF, Finset.mem_singleton] at hm; exact hm
        have hcol_last : cDensePathWitness k (Sum.inl (Sum.inr (⟨k - 1, by omega⟩, 8))) = 1 := by
          simp [cDensePathWitness, show ¬ (k - 1 + 1 < k) by omega]
        rcases hmem e₁ h₁ with rfl | rfl <;> rcases hmem e₂ h₂ with rfl | rfl
        · exact absurd rfl hne
        · rw [hcol_last]; simp [cDensePathWitness]
        · rw [hcol_last]; simp [cDensePathWitness]
        · exact absurd rfl hne
    · have hmem : ∀ e, (GDensePath hk heven).Inc (Sum.inr (b, r)) e →
          e = densePathArr b r ∨ e = Sum.inl (Sum.inr (b, r)) ∨ e = densePathMatchOf heven (Sum.inr (b, r)) := by
        intro e hinc
        by_cases heN : e ∈ NDensePath k
        · exact Or.inr (Or.inr (densePath_inc_N_eq hk heven (Sum.inr (b, r)) e heN hinc))
        · have hF := densePath_incEdgesIn_F_block hk heven b r
          have hm : e ∈ (GDensePath hk heven).incEdgesIn (Finset.univ \ NDensePath k) (Sum.inr (b, r)) :=
            Multigraph.mem_incEdgesIn.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heN⟩, hinc⟩
          rw [hF, Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.imp id Or.inl
      have hcol_arr : cDensePathWitness k (densePathArr b r) =
          match r.1 with | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 0 | 7 => 1 | _ => 0 := by
        fin_cases r <;> simp only [densePathArr, cDensePathWitness]
        · by_cases hb : 0 < b.1
          · simp [hb, show b.1 - 1 + 1 < k by omega]
          · simp [hb]
        all_goals simp
      have hcol_cur : cDensePathWitness k (Sum.inl (Sum.inr (b, r))) =
          match r.1 with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 1 | 7 => 0 | _ => (if b.1 + 1 < k then 3 else 1) := by
        fin_cases r <;> simp [cDensePathWitness]
      have hcol_m : cDensePathWitness k (densePathMatchOf heven (Sum.inr (b, r))) =
          match r.1 with | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 2 | 6 => 3 | 7 => 2 | _ => 2 := by
        fin_cases r <;> simp [densePathMatchOf, cDensePathWitness]
      rcases hmem e₁ h₁ with rfl | rfl | rfl <;> rcases hmem e₂ h₂ with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [hcol_arr, hcol_cur]; fin_cases r <;> try decide
        all_goals (by_cases hb : b.1 + 1 < k <;> simp [hb])
      · rw [hcol_arr, hcol_m]; fin_cases r <;> decide
      · rw [hcol_cur, hcol_arr]; fin_cases r <;> try decide
        all_goals (by_cases hb : b.1 + 1 < k <;> simp [hb])
      · exact absurd rfl hne
      · rw [hcol_cur, hcol_m]; fin_cases r <;> try decide
        all_goals (by_cases hb : b.1 + 1 < k <;> simp [hb])
      · rw [hcol_m, hcol_arr]; fin_cases r <;> decide
      · rw [hcol_m, hcol_cur]; fin_cases r <;> try decide
        all_goals (by_cases hb : b.1 + 1 < k <;> simp [hb])
      · exact absurd rfl hne

/-- **Proposition 49.3 (`z:prop:dense`, `9k + 2` Hamilton path family)**:
For every positive even `k`, `GDensePath hk heven` is a connected simple graph on `9 * k + 2`
vertices with perfect matching `NDensePath k`, complementary directed Hamilton path `F`, and
3-element lists from `Fin 4`, having `3 * (k / 2)` active unmarked edges (`IsActiveUnmarked`),
where every proper list colouring has at least `k` bad ends and at least `k / 2` bad edges,
attained simultaneously by `cDensePathWitness k`. -/
theorem proposition_67_3_dense_path {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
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
  classical
  let G := GDensePath hk heven
  let N := NDensePath k
  let O := ODensePath hk heven
  let L := LDensePath k
  refine ⟨by simp [DensePathV]; omega, densePath_connected hk heven, densePath_simple hk heven,
    densePath_pm hk heven, ?_, ?_, ?_, ?_⟩
  · intro e; rcases e with (⟨⟩ | ⟨b, r⟩) | (⟨⟩ | (⟨_, t⟩ | ⟨_, t⟩))
    · simp [LDensePath, triple023]
    · fin_cases r <;> simp [LDensePath, triple012, triple013, triple023]
      by_cases hb : b.1 + 1 < k <;> simp [hb]
    · simp [LDensePath, triple012]
    · fin_cases t <;> simp [LDensePath, triple012]
    · fin_cases t <;> simp [LDensePath, triple023, triple013, triple123]
  · have heq : Finset.univ.filter (fun m => IsActiveUnmarked G L N O m) =
        Finset.univ.image (fun pt : Fin (k / 2) × Fin 3 => (Sum.inr (Sum.inr (Sum.inr pt)) : DensePathE k)) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, G, L, N, O, densePath_active_iff]
      rcases m with _ | (_ | (_ | ⟨p, t⟩)) <;> simp
    rw [heq, Finset.card_image_of_injective _ (fun a b h => by injection h with h'; injection h' with h''; injection h'')]
    simp [mul_comm]
  · intro c hc
    have hbadEnds_ge : k ≤ (Finset.univ.filter (fun v => IsBadEnd G L N O c v)).card := by
      let f : Fin k → DensePathV k := fun b =>
        Sum.inr (b, Classical.choose (densePath_block_has_bad_end hk heven c hc b))
      have hfinj : Function.Injective f := fun b₁ b₂ h => by injection h with h'; exact congrArg Prod.fst h'
      have hfsub : Finset.univ.image f ⊆ Finset.univ.filter (fun v => IsBadEnd G L N O c v) := by
        intro v hv; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec (densePath_block_has_bad_end hk heven c hc b)).2⟩
      calc k = (Finset.univ : Finset (Fin k)).card := by simp
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
        _ ≤ _ := Finset.card_le_card hfsub
    have hbadEdges_ge : k / 2 ≤ (Finset.univ.filter (fun m => IsBadEdge G L N O c m)).card := by
      have h2 := badEnds_le_two_mul_badEdges G L N (densePath_pm hk heven).1 O c
      omega
    exact ⟨hbadEnds_ge, hbadEdges_ge⟩
  · have hbad_iff : ∀ v : DensePathV k, IsBadEnd G L N O (cDensePathWitness k) v ↔ ∃ b : Fin k, v = Sum.inr (b, 6) := by
      intro v
      rcases v with u | ⟨b, r⟩
      · constructor
        · rintro ⟨m, _, _, _, h2⟩
          cases u
          · rw [densePath_incEdgesIn_F_U] at h2
            have hle : (({Sum.inl (Sum.inl ())} : Finset (DensePathE k)).image (cDensePathWitness k) ∩ L m).card ≤ 1 := by
              calc _ ≤ (({Sum.inl (Sum.inl ())} : Finset (DensePathE k)).image (cDensePathWitness k)).card :=
                    Finset.card_le_card Finset.inter_subset_left
                _ ≤ 1 := by simp
            omega
          · rw [densePath_incEdgesIn_F_V] at h2
            have hle : (({Sum.inl (Sum.inr (⟨k - 1, by omega⟩, 8))} : Finset (DensePathE k)).image (cDensePathWitness k) ∩ L m).card ≤ 1 := by
              calc _ ≤ (({Sum.inl (Sum.inr (⟨k - 1, by omega⟩, 8))} : Finset (DensePathE k)).image (cDensePathWitness k)).card :=
                    Finset.card_le_card Finset.inter_subset_left
                _ ≤ 1 := by simp
            omega
        · rintro ⟨_, h⟩; simp at h
      · have hF := densePath_incEdgesIn_F_block hk heven b r
        have hcol_arr : cDensePathWitness k (densePathArr b r) =
            match r.1 with | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 0 | 7 => 1 | _ => 0 := by
          fin_cases r <;> simp only [densePathArr, cDensePathWitness]
          · by_cases hb : 0 < b.1
            · simp [hb, show b.1 - 1 + 1 < k by omega]
            · simp [hb]
          all_goals simp
        have hcol_cur : cDensePathWitness k (Sum.inl (Sum.inr (b, r))) =
            match r.1 with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 1 | 7 => 0 | _ => (if b.1 + 1 < k then 3 else 1) := by
          fin_cases r <;> simp [cDensePathWitness]
        constructor
        · rintro ⟨m, hmN, hunm, hvm, h2⟩
          rw [densePath_inc_N_eq hk heven (Sum.inr (b, r)) m hmN hvm] at hunm h2
          rw [hF, Finset.image_insert, Finset.image_singleton, hcol_arr, hcol_cur] at h2
          fin_cases r <;>
            simp [G, N, O, L, densePathMatchOf, LDensePath, densePath_marked_iff, triple012, triple013, triple023, triple123] at hunm h2 ⊢
          all_goals (exfalso; revert h2; decide)
        · rintro ⟨b', hEq⟩
          injection hEq with h'; injection h' with hb hr; subst hb; subst hr
          refine ⟨densePathMatchOf heven (Sum.inr (b, 6)), densePathMatchOf_mem_N heven _, ?_, densePathMatchOf_inc hk heven _, ?_⟩
          · rw [densePath_marked_iff]; simp [densePathMatchOf]
          · rw [hF, Finset.image_insert, Finset.image_singleton, hcol_arr, hcol_cur]
            change 2 ≤ (({0, 1} : Finset (Fin 4)) ∩ triple013).card
            decide
    refine ⟨densePath_witness_proper hk heven, ?_, ?_⟩
    · have heq : Finset.univ.filter (fun v => IsBadEnd G L N O (cDensePathWitness k) v) =
          Finset.univ.image (fun b : Fin k => (Sum.inr (b, (6 : Fin 9)) : DensePathV k)) := by
        ext v; simp [hbad_iff, eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun a b h => by injection h with h'; exact congrArg Prod.fst h')]
      simp
    · have hbadE_iff : ∀ m : DensePathE k, IsBadEdge G L N O (cDensePathWitness k) m ↔
          ∃ p : Fin (k / 2), m = Sum.inr (Sum.inr (Sum.inr (p, 1))) := by
        intro m
        constructor
        · rintro ⟨hmN, hunm, v, hvm, h2⟩
          have hbadv : IsBadEnd G L N O (cDensePathWitness k) v := ⟨m, hmN, hunm, hvm, h2⟩
          obtain ⟨b, rfl⟩ := (hbad_iff v).mp hbadv
          have hm_eq := densePath_inc_N_eq hk heven (Sum.inr (b, 6)) m hmN hvm
          exact ⟨⟨b.1 / 2, by omega⟩, hm_eq⟩
        · rintro ⟨p, rfl⟩
          refine ⟨by simp [N, NDensePath], by rw [densePath_marked_iff]; simp,
            Sum.inr (⟨2 * p.1, by omega⟩, 6), by change _ ∈ s(_, _); simp [G, GDensePath, densePathUnmarkEnds, denseUnmarkEnds, denseUnmarkPos], ?_⟩
          have hF := densePath_incEdgesIn_F_block hk heven ⟨2 * p.1, by omega⟩ 6
          rw [hF, Finset.image_insert, Finset.image_singleton]
          have hp : cDensePathWitness k (densePathArr ⟨2 * p.1, by omega⟩ 6) = 0 := by
            simp [densePathArr, cDensePathWitness]
          have hc : cDensePathWitness k (Sum.inl (Sum.inr (⟨2 * p.1, by omega⟩, 6))) = 1 := by
            simp [cDensePathWitness]
          rw [hp, hc]
          change 2 ≤ (({0, 1} : Finset (Fin 4)) ∩ triple013).card
          decide
      have heq : Finset.univ.filter (fun m => IsBadEdge G L N O (cDensePathWitness k) m) =
          Finset.univ.image (fun p : Fin (k / 2) => (Sum.inr (Sum.inr (Sum.inr (p, 1))) : DensePathE k)) := by
        ext m; simp [hbadE_iff, eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun a b h => by injection h with h'; injection h' with h''; injection h'' with h'''; exact congrArg Prod.fst h''')]
      simp

end DensePath

end LocalListEdgeColouring
