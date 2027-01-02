-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalListEdgeColouring.Core
public import LocalListEdgeColouring.PaperDefs

import Mathlib.Tactic

@[expose] public section

namespace LocalListEdgeColouring

/-!
# Part VIII (Sections 48 & 49): The 12-Vertex Triangle Threshold and Sharp One-Third Constructions

Proves:
- `block_triangle_obstruction`: the core 9-vertex block implication (`C₁q = 0 ↔ qA₁ = 0`)
- `proposition_66_1_twelve_path` & `proposition_66_1_twelve_cycle` (Proposition `z:prop:twelve`)
- `proposition_67_3_dense_cycle` & `proposition_67_3_dense_path` (Proposition `z:prop:dense`)
-/

-- `IsMarkedEdge`, `IsBadEnd`, `IsBadEdge`, `IsActiveUnmarked`, and decidability instances are in `PaperDefs`.

/-!
## Core 9-Vertex Block Implication (used in BOTH Proposition `z:prop:twelve` and Proposition `z:prop:dense`)
-/

section BlockObstruction

/-- Core combinatorial obstruction of a 9-vertex triangle block
`(p₁, B₁, C₁, q, A₁, B₂, p₂, A₂, C₂)` with `X = {0, 1, 2}`:
if `p₁B₁ = 1`, `p₂A₂ = 2`, all six triangle/matching edges (`A, B, C, B₁C₁, A₁B₂, A₂C₂`)
and `C₁q, qA₁` take values in `{0, 1, 2}` respecting local properness, then `qA₁ = 0 ↔ C₁q = 0`,
contradicting `C₁q ≠ qA₁` when one of them must equal `0`! -/
lemma block_triangle_obstruction
    (cA cB cC c_p1B1 c_B1C1 c_C1q c_qA1 c_A1B2 c_p2A2 c_A2C2 : Fin 4)
    (hA : cA ≠ 3) (hB : cB ≠ 3) (hC : cC ≠ 3)
    (h_B1C1 : c_B1C1 ≠ 3) (h_C1q : c_C1q ≠ 3) (h_qA1 : c_qA1 ≠ 3)
    (h_A1B2 : c_A1B2 ≠ 3) (h_A2C2 : c_A2C2 ≠ 3)
    (hp1B1 : c_p1B1 = 1) (hp2A2 : c_p2A2 = 2)
    -- Properness at `B₁, C₁, q, A₁, B₂, A₂, C₂`:
    (h_B1_1 : c_p1B1 ≠ c_B1C1) (h_B1_2 : c_p1B1 ≠ cB) (h_B1_3 : c_B1C1 ≠ cB)
    (h_C1_1 : c_B1C1 ≠ c_C1q) (h_C1_2 : c_B1C1 ≠ cC) (h_C1_3 : c_C1q ≠ cC)
    (h_q_1 : c_C1q ≠ c_qA1)
    (h_A1_1 : c_qA1 ≠ c_A1B2) (h_A1_2 : c_qA1 ≠ cA) (h_A1_3 : c_A1B2 ≠ cA)
    (h_B2_1 : c_A1B2 ≠ cB)
    (h_A2_1 : c_p2A2 ≠ c_A2C2) (h_A2_2 : c_p2A2 ≠ cA) (h_A2_3 : c_A2C2 ≠ cA)
    (h_C2_1 : c_A2C2 ≠ cC) :
    ¬ (c_C1q = 0 ∨ c_qA1 = 0) := by
  have hv : ∀ x : Fin 4, x ≠ 3 → x.1 < 3 := fun x hx => by
    have := x.2; have : x.1 ≠ 3 := fun h => hx (Fin.ext h); omega
  have hne : ∀ x y : Fin 4, x ≠ y → x.1 ≠ y.1 := fun x y h heq => h (Fin.ext heq)
  have hA' := hv cA hA; have hB' := hv cB hB; have hC' := hv cC hC
  have hB1C1' := hv c_B1C1 h_B1C1; have hC1q' := hv c_C1q h_C1q; have hqA1' := hv c_qA1 h_qA1
  have hA1B2' := hv c_A1B2 h_A1B2; have hA2C2' := hv c_A2C2 h_A2C2
  have hp1' : c_p1B1.1 = 1 := congrArg Fin.val hp1B1
  have hp2' : c_p2A2.1 = 2 := congrArg Fin.val hp2A2
  have e1 := hne _ _ h_B1_1; have e2 := hne _ _ h_B1_2; have e3 := hne _ _ h_B1_3
  have e4 := hne _ _ h_C1_1; have e5 := hne _ _ h_C1_2; have e6 := hne _ _ h_C1_3
  have e7 := hne _ _ h_q_1
  have e8 := hne _ _ h_A1_1; have e9 := hne _ _ h_A1_2; have e10 := hne _ _ h_A1_3
  have e11 := hne _ _ h_B2_1
  have e12 := hne _ _ h_A2_1; have e13 := hne _ _ h_A2_2; have e14 := hne _ _ h_A2_3
  have e15 := hne _ _ h_C2_1
  rintro (h0 | h0)
  · have h0' : c_C1q.1 = 0 := congrArg Fin.val h0; omega
  · have h0' : c_qA1.1 = 0 := congrArg Fin.val h0; omega

end BlockObstruction

/-!
## Proposition 48.1 (`z:prop:twelve`): 12-Vertex Triangle Threshold (Path and Cubic Hamilton Cycle)
-/

section TwelveVertex

-- 12-vertex constructions `G12Path`, `G12Cycle`, `N12*`, `O12*`, `L12*`, `c12*` are in `PaperDefs`.

lemma G12Path_simple : G12Path.IsSimple := by decide
lemma G12Path_pm : G12Path.IsPerfectMatching N12Path := by decide
lemma G12Path_lists_card : ∀ e, (L12Path e).card = 3 := by decide
lemma G12Path_marked_iff (m : Fin 6) :
    IsMarkedEdge G12Path L12Path N12Path O12Path (Sum.inr m) ↔ m.1 < 3 := by
  fin_cases m <;> decide

lemma G12Cycle_simple : G12Cycle.IsSimple := by decide
lemma G12Cycle_cubic : G12Cycle.IsCubic := by decide
lemma G12Cycle_pm : G12Cycle.IsPerfectMatching N12Cycle := by decide
lemma G12Cycle_lists_card : ∀ e, (L12Cycle e).card = 3 := by decide
lemma G12Cycle_marked_iff (m : Fin 6) :
    IsMarkedEdge G12Cycle L12Cycle N12Cycle O12Cycle (Sum.inr m) ↔ m.1 < 3 := by
  fin_cases m <;> decide

/-- Helper: if a vertex has degree 2 in `F` with arriving colour in `M` and departing colour
in `M`, then the vertex uses 2 colours of `M` on `F` (when the colouring is proper). -/
lemma two_colors_of_mem_both {V E C : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]
    (G : Multigraph V E) (F : Finset E) (c : E → C) (v : V) (M : Finset C)
    (e₁ e₂ : E) (h₁ : e₁ ∈ F) (h₂ : e₂ ∈ F) (hi₁ : G.Inc v e₁) (hi₂ : G.Inc v e₂)
    (hne : c e₁ ≠ c e₂) (hm₁ : c e₁ ∈ M) (hm₂ : c e₂ ∈ M) :
    2 ≤ ((G.incEdgesIn F v).image c ∩ M).card := by
  have hsub : ({c e₁, c e₂} : Finset C) ⊆ (G.incEdgesIn F v).image c ∩ M := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨e₁, Multigraph.mem_incEdgesIn.mpr ⟨h₁, hi₁⟩, rfl⟩, hm₁⟩
    · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨e₂, Multigraph.mem_incEdgesIn.mpr ⟨h₂, hi₂⟩, rfl⟩, hm₂⟩
  calc 2 = ({c e₁, c e₂} : Finset C).card := (Finset.card_pair hne).symm
    _ ≤ ((G.incEdgesIn F v).image c ∩ M).card := Finset.card_le_card hsub

/-- Proposition 48.1 (`z:prop:twelve`, Hamilton path case): `G12Path` is simple on 12 vertices
with perfect matching `N12Path`, complementary directed Hamilton path, 3-lists from `Fin 4`,
marks `{A, B, C}` sharing common list `012` whose contact graph is a triangle, every proper
list colouring has at least 1 bad end, and `c12PathWitness` achieves exactly 1 bad end. -/
theorem proposition_66_1_twelve_path :
    G12Path.IsSimple ∧
    G12Path.IsPerfectMatching N12Path ∧
    (∀ e, (L12Path e).card = 3) ∧
    (∀ m : Fin 6, IsMarkedEdge G12Path L12Path N12Path O12Path (Sum.inr m) ↔ m.1 < 3) ∧
    (∀ c, G12Path.IsProperListColoring L12Path c →
      1 ≤ (Finset.univ.filter (fun v => IsBadEnd G12Path L12Path N12Path O12Path c v)).card) ∧
    (G12Path.IsProperListColoring L12Path c12PathWitness ∧
      (Finset.univ.filter (fun v => IsBadEnd G12Path L12Path N12Path O12Path c12PathWitness v)).card = 1) := by
  refine ⟨G12Path_simple, G12Path_pm, G12Path_lists_card, G12Path_marked_iff, ?_, ?_⟩
  · intro c ⟨hcL, hcP⟩
    by_contra hlt
    have hnone : ∀ v : Fin 12, ¬ IsBadEnd G12Path L12Path N12Path O12Path c v := by
      intro v hv
      have hpos : 0 < (Finset.univ.filter (fun w => IsBadEnd G12Path L12Path N12Path O12Path c w)).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      omega
    -- Neither `p₁ = 3`, `p₂ = 9`, nor `q = 6` is bad!
    have hp1_not : ¬ (2 ≤ ((G12Path.incEdgesIn (Finset.univ \ N12Path) 3).image c ∩ triple023).card) := by
      intro h2; apply hnone 3
      exact ⟨Sum.inr 3, by decide, by rw [G12Path_marked_iff]; decide, by decide, h2⟩
    have hp2_not : ¬ (2 ≤ ((G12Path.incEdgesIn (Finset.univ \ N12Path) 9).image c ∩ triple013).card) := by
      intro h2; apply hnone 9
      exact ⟨Sum.inr 4, by decide, by rw [G12Path_marked_iff]; decide, by decide, h2⟩
    have hq_not : ¬ (2 ≤ ((G12Path.incEdgesIn (Finset.univ \ N12Path) 6).image c ∩ triple123).card) := by
      intro h2; apply hnone 6
      exact ⟨Sum.inr 5, by decide, by rw [G12Path_marked_iff]; decide, by decide, h2⟩
    -- Force `c (Sum.inl 3) = 1` (`p₁B₁`), `c (Sum.inl 9) = 2` (`p₂A₂`), and `c (Sum.inl 5) = 0 ∨ c (Sum.inl 6) = 0`!
    have hc_p1B1 : c (Sum.inl 3) = 1 := by
      have hmem : c (Sum.inl 3) ∈ triple012 := hcL (Sum.inl 3)
      have harr : c (Sum.inl 2) ∈ triple023 := hcL (Sum.inl 2)
      have hne : c (Sum.inl 2) ≠ c (Sum.inl 3) := hcP 3 (Sum.inl 2) (Sum.inl 3) (by decide) (by decide) (by decide)
      by_contra hne1
      have hmem023 : c (Sum.inl 3) ∈ triple023 := by
        generalize hx : c (Sum.inl 3) = x at hmem hne1 ⊢
        fin_cases x <;> simp_all [triple012, triple023]
      exact hp1_not (two_colors_of_mem_both G12Path (Finset.univ \ N12Path) c 3 triple023
        (Sum.inl 2) (Sum.inl 3) (by decide) (by decide) (by decide) (by decide) hne harr hmem023)
    have hc_p2A2 : c (Sum.inl 9) = 2 := by
      have hmem : c (Sum.inl 9) ∈ triple012 := hcL (Sum.inl 9)
      have harr : c (Sum.inl 8) ∈ triple013 := hcL (Sum.inl 8)
      have hne : c (Sum.inl 8) ≠ c (Sum.inl 9) := hcP 9 (Sum.inl 8) (Sum.inl 9) (by decide) (by decide) (by decide)
      by_contra hne2
      have hmem013 : c (Sum.inl 9) ∈ triple013 := by
        generalize hx : c (Sum.inl 9) = x at hmem hne2 ⊢
        fin_cases x <;> simp_all [triple012, triple013]
      exact hp2_not (two_colors_of_mem_both G12Path (Finset.univ \ N12Path) c 9 triple013
        (Sum.inl 8) (Sum.inl 9) (by decide) (by decide) (by decide) (by decide) hne harr hmem013)
    have hc_q0 : c (Sum.inl 5) = 0 ∨ c (Sum.inl 6) = 0 := by
      by_contra hno; push Not at hno
      have h5 : c (Sum.inl 5) ∈ triple123 := by
        have hm := hcL (Sum.inl 5); have hn0 := hno.1
        generalize hx : c (Sum.inl 5) = x at hm hn0 ⊢
        fin_cases x <;> simp_all [triple012, triple123]
      have h6 : c (Sum.inl 6) ∈ triple123 := by
        have hm := hcL (Sum.inl 6); have hn0 := hno.2
        generalize hx : c (Sum.inl 6) = x at hm hn0 ⊢
        fin_cases x <;> simp_all [triple012, triple123]
      have hne : c (Sum.inl 5) ≠ c (Sum.inl 6) := hcP 6 (Sum.inl 5) (Sum.inl 6) (by decide) (by decide) (by decide)
      exact hq_not (two_colors_of_mem_both G12Path (Finset.univ \ N12Path) c 6 triple123
        (Sum.inl 5) (Sum.inl 6) (by decide) (by decide) (by decide) (by decide) hne h5 h6)
    have hnot3 : ∀ e : Edge12Path, L12Path e = triple012 → c e ≠ 3 := by
      intro e he h3; have := hcL e; rw [he, h3] at this; simp [triple012] at this
    exact block_triangle_obstruction
      (c (Sum.inr 0)) (c (Sum.inr 1)) (c (Sum.inr 2))
      (c (Sum.inl 3)) (c (Sum.inl 4)) (c (Sum.inl 5)) (c (Sum.inl 6))
      (c (Sum.inl 7)) (c (Sum.inl 9)) (c (Sum.inl 10))
      (hnot3 _ rfl) (hnot3 _ rfl) (hnot3 _ rfl)
      (hnot3 _ rfl) (hnot3 _ rfl) (hnot3 _ rfl) (hnot3 _ rfl) (hnot3 _ rfl)
      hc_p1B1 hc_p2A2
      (hcP 4 (Sum.inl 3) (Sum.inl 4) (by decide) (by decide) (by decide))
      (hcP 4 (Sum.inl 3) (Sum.inr 1) (by decide) (by decide) (by decide))
      (hcP 4 (Sum.inl 4) (Sum.inr 1) (by decide) (by decide) (by decide))
      (hcP 5 (Sum.inl 4) (Sum.inl 5) (by decide) (by decide) (by decide))
      (hcP 5 (Sum.inl 4) (Sum.inr 2) (by decide) (by decide) (by decide))
      (hcP 5 (Sum.inl 5) (Sum.inr 2) (by decide) (by decide) (by decide))
      (hcP 6 (Sum.inl 5) (Sum.inl 6) (by decide) (by decide) (by decide))
      (hcP 7 (Sum.inl 6) (Sum.inl 7) (by decide) (by decide) (by decide))
      (hcP 7 (Sum.inl 6) (Sum.inr 0) (by decide) (by decide) (by decide))
      (hcP 7 (Sum.inl 7) (Sum.inr 0) (by decide) (by decide) (by decide))
      (hcP 8 (Sum.inl 7) (Sum.inr 1) (by decide) (by decide) (by decide))
      (hcP 10 (Sum.inl 9) (Sum.inl 10) (by decide) (by decide) (by decide))
      (hcP 10 (Sum.inl 9) (Sum.inr 0) (by decide) (by decide) (by decide))
      (hcP 10 (Sum.inl 10) (Sum.inr 0) (by decide) (by decide) (by decide))
      (hcP 11 (Sum.inl 10) (Sum.inr 2) (by decide) (by decide) (by decide))
      hc_q0
  · refine ⟨by decide, by decide⟩

/-- Proposition 48.1 (`z:prop:twelve`, cubic Hamilton cycle case): `G12Cycle` is simple and cubic
on 12 vertices with perfect matching `N12Cycle`, complementary directed Hamilton cycle, 3-lists
from `Fin 4`, marks `{A, B, C}` sharing common list `012` whose contact graph is a triangle,
every proper list colouring has at least 1 bad end, and `c12CycleWitness` achieves exactly 1 bad end. -/
theorem proposition_66_1_twelve_cycle :
    G12Cycle.IsSimple ∧
    G12Cycle.IsCubic ∧
    G12Cycle.IsPerfectMatching N12Cycle ∧
    (∀ e, (L12Cycle e).card = 3) ∧
    (∀ m : Fin 6, IsMarkedEdge G12Cycle L12Cycle N12Cycle O12Cycle (Sum.inr m) ↔ m.1 < 3) ∧
    (∀ c, G12Cycle.IsProperListColoring L12Cycle c →
      1 ≤ (Finset.univ.filter (fun v => IsBadEnd G12Cycle L12Cycle N12Cycle O12Cycle c v)).card) ∧
    (G12Cycle.IsProperListColoring L12Cycle c12CycleWitness ∧
      (Finset.univ.filter (fun v => IsBadEnd G12Cycle L12Cycle N12Cycle O12Cycle c12CycleWitness v)).card = 1) := by
  refine ⟨G12Cycle_simple, G12Cycle_cubic, G12Cycle_pm, G12Cycle_lists_card, G12Cycle_marked_iff, ?_, ?_⟩
  · intro c ⟨hcL, hcP⟩
    by_contra hlt
    have hnone : ∀ v : Fin 12, ¬ IsBadEnd G12Cycle L12Cycle N12Cycle O12Cycle c v := by
      intro v hv
      have hpos : 0 < (Finset.univ.filter (fun w => IsBadEnd G12Cycle L12Cycle N12Cycle O12Cycle c w)).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      omega
    have hp1_not : ¬ (2 ≤ ((G12Cycle.incEdgesIn (Finset.univ \ N12Cycle) 3).image c ∩ triple023).card) := by
      intro h2; apply hnone 3
      exact ⟨Sum.inr 3, by decide, by rw [G12Cycle_marked_iff]; decide, by decide, h2⟩
    have hp2_not : ¬ (2 ≤ ((G12Cycle.incEdgesIn (Finset.univ \ N12Cycle) 9).image c ∩ triple013).card) := by
      intro h2; apply hnone 9
      exact ⟨Sum.inr 4, by decide, by rw [G12Cycle_marked_iff]; decide, by decide, h2⟩
    have hq_not : ¬ (2 ≤ ((G12Cycle.incEdgesIn (Finset.univ \ N12Cycle) 6).image c ∩ triple123).card) := by
      intro h2; apply hnone 6
      exact ⟨Sum.inr 5, by decide, by rw [G12Cycle_marked_iff]; decide, by decide, h2⟩
    have hc_p1B1 : c (Sum.inl 3) = 1 := by
      have hmem : c (Sum.inl 3) ∈ triple012 := hcL (Sum.inl 3)
      have harr : c (Sum.inl 2) ∈ triple023 := hcL (Sum.inl 2)
      have hne : c (Sum.inl 2) ≠ c (Sum.inl 3) := hcP 3 (Sum.inl 2) (Sum.inl 3) (by decide) (by decide) (by decide)
      by_contra hne1
      have hmem023 : c (Sum.inl 3) ∈ triple023 := by
        generalize hx : c (Sum.inl 3) = x at hmem hne1 ⊢
        fin_cases x <;> simp_all [triple012, triple023]
      exact hp1_not (two_colors_of_mem_both G12Cycle (Finset.univ \ N12Cycle) c 3 triple023
        (Sum.inl 2) (Sum.inl 3) (by decide) (by decide) (by decide) (by decide) hne harr hmem023)
    have hc_p2A2 : c (Sum.inl 9) = 2 := by
      have hmem : c (Sum.inl 9) ∈ triple012 := hcL (Sum.inl 9)
      have harr : c (Sum.inl 8) ∈ triple013 := hcL (Sum.inl 8)
      have hne : c (Sum.inl 8) ≠ c (Sum.inl 9) := hcP 9 (Sum.inl 8) (Sum.inl 9) (by decide) (by decide) (by decide)
      by_contra hne2
      have hmem013 : c (Sum.inl 9) ∈ triple013 := by
        generalize hx : c (Sum.inl 9) = x at hmem hne2 ⊢
        fin_cases x <;> simp_all [triple012, triple013]
      exact hp2_not (two_colors_of_mem_both G12Cycle (Finset.univ \ N12Cycle) c 9 triple013
        (Sum.inl 8) (Sum.inl 9) (by decide) (by decide) (by decide) (by decide) hne harr hmem013)
    have hc_q0 : c (Sum.inl 5) = 0 ∨ c (Sum.inl 6) = 0 := by
      by_contra hno; push Not at hno
      have h5 : c (Sum.inl 5) ∈ triple123 := by
        have hm := hcL (Sum.inl 5); have hn0 := hno.1
        generalize hx : c (Sum.inl 5) = x at hm hn0 ⊢
        fin_cases x <;> simp_all [triple012, triple123]
      have h6 : c (Sum.inl 6) ∈ triple123 := by
        have hm := hcL (Sum.inl 6); have hn0 := hno.2
        generalize hx : c (Sum.inl 6) = x at hm hn0 ⊢
        fin_cases x <;> simp_all [triple012, triple123]
      have hne : c (Sum.inl 5) ≠ c (Sum.inl 6) := hcP 6 (Sum.inl 5) (Sum.inl 6) (by decide) (by decide) (by decide)
      exact hq_not (two_colors_of_mem_both G12Cycle (Finset.univ \ N12Cycle) c 6 triple123
        (Sum.inl 5) (Sum.inl 6) (by decide) (by decide) (by decide) (by decide) hne h5 h6)
    have hnot3 : ∀ e : Edge12Cycle, L12Cycle e = triple012 → c e ≠ 3 := by
      intro e he h3; have := hcL e; rw [he, h3] at this; simp [triple012] at this
    exact block_triangle_obstruction
      (c (Sum.inr 0)) (c (Sum.inr 1)) (c (Sum.inr 2))
      (c (Sum.inl 3)) (c (Sum.inl 4)) (c (Sum.inl 5)) (c (Sum.inl 6))
      (c (Sum.inl 7)) (c (Sum.inl 9)) (c (Sum.inl 10))
      (hnot3 _ rfl) (hnot3 _ rfl) (hnot3 _ rfl)
      (hnot3 _ rfl) (hnot3 _ rfl) (hnot3 _ rfl) (hnot3 _ rfl) (hnot3 _ rfl)
      hc_p1B1 hc_p2A2
      (hcP 4 (Sum.inl 3) (Sum.inl 4) (by decide) (by decide) (by decide))
      (hcP 4 (Sum.inl 3) (Sum.inr 1) (by decide) (by decide) (by decide))
      (hcP 4 (Sum.inl 4) (Sum.inr 1) (by decide) (by decide) (by decide))
      (hcP 5 (Sum.inl 4) (Sum.inl 5) (by decide) (by decide) (by decide))
      (hcP 5 (Sum.inl 4) (Sum.inr 2) (by decide) (by decide) (by decide))
      (hcP 5 (Sum.inl 5) (Sum.inr 2) (by decide) (by decide) (by decide))
      (hcP 6 (Sum.inl 5) (Sum.inl 6) (by decide) (by decide) (by decide))
      (hcP 7 (Sum.inl 6) (Sum.inl 7) (by decide) (by decide) (by decide))
      (hcP 7 (Sum.inl 6) (Sum.inr 0) (by decide) (by decide) (by decide))
      (hcP 7 (Sum.inl 7) (Sum.inr 0) (by decide) (by decide) (by decide))
      (hcP 8 (Sum.inl 7) (Sum.inr 1) (by decide) (by decide) (by decide))
      (hcP 10 (Sum.inl 9) (Sum.inl 10) (by decide) (by decide) (by decide))
      (hcP 10 (Sum.inl 9) (Sum.inr 0) (by decide) (by decide) (by decide))
      (hcP 10 (Sum.inl 10) (Sum.inr 0) (by decide) (by decide) (by decide))
      (hcP 11 (Sum.inl 10) (Sum.inr 2) (by decide) (by decide) (by decide))
      hc_q0
  · refine ⟨by decide, by decide⟩

end TwelveVertex

end LocalListEdgeColouring
