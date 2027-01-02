-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalListEdgeColouring.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Fin

import Mathlib.Tactic

/-!
# Shared Pure Definitions for *The List Edge Colouring Conjecture Holds for Distinct Incident 3-Lists* (Version 1)

Pure definitions referenced by the compared theorem statements in
`LocalListEdgeColouring/Statements.lean` and mirrored in `LocalListEdgeColouringChallenge.lean`:
- Section 4 (`matchListAt`),
- Section 10 (`otherOfPair`, `dirCycNext`),
- Sections 46–49 (`IsRigidGap`, `GapValidTrans`, `IsMarkedEdge`, `IsBadEnd`, `IsBadEdge`,
  `IsActiveUnmarked`, `sortedReqList`, `cycleGapLen`, `cycleGapStart`, `cycleGapStop`,
  `cycleGapLists`, `CycleAllGapsRigid`, `cycleChangeCount`, `CyclePassesParityTest`,
  `ContactAdj`, `CClass`, `CClassTheta`, `tentPre`, the 12-vertex constructions `G12Path`
  and `G12Cycle`, and the `9k` / `9k+2` dense constructions `GDenseCycle` and `GDensePath`).
-/

@[expose] public section

namespace LocalListEdgeColouring

/-! ### Section 4 (`matchListAt`) -/

/-- The matching list `P(v)` at vertex `v` for a matching `N`, or `∅` if `v` is not covered by `N`. -/
noncomputable def matchListAt {V E C : Type*} [DecidableEq V] (G : Multigraph V E) (L : E → Finset C)
    (N : Finset E) (v : V) : Finset C :=
  if h : ∃ m ∈ N, G.Inc v m then L (Classical.choose h) else ∅

/-! ### Section 10 (`otherOfPair`, `dirCycNext`) -/

/-- Given a 2-element finset `A` and an element `b ∈ A`, the unique other element of `A`. -/
noncomputable def otherOfPair {C : Type*} [DecidableEq C] (A : Finset C) (b : C) : C :=
  if h : (A.erase b).Nonempty then Classical.choose h else b

/-- Next index on a directed cycle of length `m ≥ 1` (allows loops `m = 1`). -/
def dirCycNext {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

/-! ### Sections 46–49: Rigid Gaps, Marked/Bad Edges, Parity Test, and Sharp Constructions -/

/-- A gap of `d ≥ 1` edges with reduced lists `L : Fin d → Finset C` (size ≥ 2) between
requests `a` (at start) and `b` (at end) is *rigid* if either `d = 1 ∧ a = b`, or all
edge lists equal a common 2-element pair containing both `a` and `b`. -/
def IsRigidGap {C : Type*} (d : ℕ) (L : Fin d → Finset C) (a b : C) : Prop :=
  (d = 1 ∧ a = b) ∨
  ∃ P : Finset C, P.card = 2 ∧ (∀ j : Fin d, L j = P) ∧ a ∈ P ∧ b ∈ P

/-- Valid colouring transition `(inBit, outBit)` across a gap of length `d ≥ 1`:
`inBit = false` means the arrival did not supply `a` (so edge 0 must take `a`);
`inBit = true` means the arrival supplied `a` (so edge 0 must avoid `a`);
`outBit = true` iff the final edge `d - 1` supplies `b`. -/
def GapValidTrans {C : Type*} (d : ℕ) (hd : 1 ≤ d) (L : Fin d → Finset C) (a b : C)
    (inBit outBit : Bool) : Prop :=
  ∃ c : Fin d → C,
    (∀ j, c j ∈ L j) ∧
    (∀ j (hj : j + 1 < d), c ⟨j, by omega⟩ ≠ c ⟨j + 1, hj⟩) ∧
    (if inBit then c ⟨0, by omega⟩ ≠ a else c ⟨0, by omega⟩ = a) ∧
    ((c ⟨d - 1, by omega⟩ = b) ↔ outBit = true)

section BadEndsDefs

variable {V E C : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]

/-- A matching edge `m ∈ N` is *marked* (relative to orientation `O` on `F = univ \ N`)
if at some endpoint `v` of degree 3 (equivalently degree 2 in `F`), its list equals the
list of the departing edge of `F` at `v`. -/
def IsMarkedEdge (G : Multigraph V E) (L : E → Finset C) (N : Finset E)
    (O : OrientedSubgraph G (Finset.univ \ N)) (m : E) : Prop :=
  m ∈ N ∧ ∃ v e, G.Inc v m ∧ G.degreeIn (Finset.univ \ N) v = 2 ∧
    e ∈ Finset.univ \ N ∧ (O.dir e).1 = v ∧ L m = L e

/-- A vertex `v` is a *bad end* of an unmarked matching edge `m ∈ N` under colouring `c`
if `m` is unmarked, `G.Inc v m`, and the incident edges of `F = univ \ N` at `v` use at
least two colours from `L m`. -/
def IsBadEnd (G : Multigraph V E) (L : E → Finset C) (N : Finset E)
    (O : OrientedSubgraph G (Finset.univ \ N)) (c : E → C) (v : V) : Prop :=
  ∃ m ∈ N, ¬ IsMarkedEdge G L N O m ∧ G.Inc v m ∧
    2 ≤ ((G.incEdgesIn (Finset.univ \ N) v).image c ∩ L m).card

/-- An unmarked matching edge `m ∈ N` is *bad* under `c` if at least one of its endpoints is bad. -/
def IsBadEdge (G : Multigraph V E) (L : E → Finset C) (N : Finset E)
    (O : OrientedSubgraph G (Finset.univ \ N)) (c : E → C) (m : E) : Prop :=
  m ∈ N ∧ ¬ IsMarkedEdge G L N O m ∧
    ∃ v, G.Inc v m ∧ 2 ≤ ((G.incEdgesIn (Finset.univ \ N) v).image c ∩ L m).card

/-- An unmarked matching edge `m ∈ N` is *active* if at least one of its endpoints has degree 3. -/
def IsActiveUnmarked (G : Multigraph V E) (L : E → Finset C) (N : Finset E)
    (O : OrientedSubgraph G (Finset.univ \ N)) (m : E) : Prop :=
  m ∈ N ∧ ¬ IsMarkedEdge G L N O m ∧ ∃ v, G.Inc v m ∧ G.degree v = 3

section DecInstances
variable [Fintype V]

instance (G : Multigraph V E) : Decidable G.IsSimple :=
  inferInstanceAs (Decidable (∀ e₁ e₂, G.ends e₁ = G.ends e₂ → e₁ = e₂))

instance (G : Multigraph V E) : Decidable G.IsCubic :=
  inferInstanceAs (Decidable (∀ v, G.degree v = 3))

instance (G : Multigraph V E) (N : Finset E) : Decidable (G.IsMatching N) :=
  inferInstanceAs (Decidable (∀ v e₁ e₂, e₁ ∈ N → e₂ ∈ N → G.Inc v e₁ → G.Inc v e₂ → e₁ = e₂))

instance (G : Multigraph V E) (N : Finset E) : Decidable (G.IsPerfectMatching N) :=
  inferInstanceAs (Decidable (G.IsMatching N ∧ ∀ v, ∃ e ∈ N, G.Inc v e))

instance (G : Multigraph V E) (c : E → C) : Decidable (G.IsProperColoring c) :=
  inferInstanceAs (Decidable (∀ v e₁ e₂, e₁ ≠ e₂ → G.Inc v e₁ → G.Inc v e₂ → c e₁ ≠ c e₂))

instance (G : Multigraph V E) (L : E → Finset C) (c : E → C) : Decidable (G.IsProperListColoring L c) :=
  inferInstanceAs (Decidable ((∀ e, c e ∈ L e) ∧ G.IsProperColoring c))

instance (G : Multigraph V E) (L : E → Finset C) (N : Finset E)
    (O : OrientedSubgraph G (Finset.univ \ N)) (m : E) : Decidable (IsMarkedEdge G L N O m) :=
  inferInstanceAs (Decidable (m ∈ N ∧ ∃ v e, G.Inc v m ∧ G.degreeIn (Finset.univ \ N) v = 2 ∧
    e ∈ Finset.univ \ N ∧ (O.dir e).1 = v ∧ L m = L e))

instance (G : Multigraph V E) (L : E → Finset C) (N : Finset E)
    (O : OrientedSubgraph G (Finset.univ \ N)) (c : E → C) (v : V) :
    Decidable (IsBadEnd G L N O c v) :=
  inferInstanceAs (Decidable (∃ m ∈ N, ¬ IsMarkedEdge G L N O m ∧ G.Inc v m ∧
    2 ≤ ((G.incEdgesIn (Finset.univ \ N) v).image c ∩ L m).card))

instance (G : Multigraph V E) (L : E → Finset C) (N : Finset E)
    (O : OrientedSubgraph G (Finset.univ \ N)) (c : E → C) (m : E) :
    Decidable (IsBadEdge G L N O c m) :=
  inferInstanceAs (Decidable (m ∈ N ∧ ¬ IsMarkedEdge G L N O m ∧
    ∃ v, G.Inc v m ∧ 2 ≤ ((G.incEdgesIn (Finset.univ \ N) v).image c ∩ L m).card))

instance (G : Multigraph V E) (L : E → Finset C) (N : Finset E)
    (O : OrientedSubgraph G (Finset.univ \ N)) (m : E) :
    Decidable (IsActiveUnmarked G L N O m) :=
  inferInstanceAs (Decidable (m ∈ N ∧ ¬ IsMarkedEdge G L N O m ∧ ∃ v, G.Inc v m ∧ G.degree v = 3))

end DecInstances

end BadEndsDefs

/-! ### Cycle Gap & Parity Test Definitions (Section 47) -/

/-- Sorted list of requesting indices on a cycle `Fin m`. -/
def sortedReqList {m : ℕ} (R : Finset (Fin m)) : List (Fin m) :=
  R.sort (· ≤ ·)

lemma sortedReqList_length {m : ℕ} (R : Finset (Fin m)) :
    (sortedReqList R).length = R.card :=
  Finset.length_sort _

/-- The length of the `idx`-th gap between consecutive requesting vertices around a cycle of length `m`. -/
def cycleGapLen {m : ℕ} (R : Finset (Fin m)) (hR : R.Nonempty)
    (idx : Fin (sortedReqList R).length) : ℕ :=
  let rL := sortedReqList R
  let k := rL.length
  let a := (rL[idx.1]'idx.2).1
  let b := (rL[(idx.1 + 1) % k]'(Nat.mod_lt _ (by dsimp [k, rL]; rw [sortedReqList_length]; exact Finset.card_pos.mpr hR))).1
  if k = 1 then m else (b + m - a) % m

/-- Start position (in `Fin m`) of the `idx`-th gap. -/
def cycleGapStart {m : ℕ} (R : Finset (Fin m)) (idx : Fin (sortedReqList R).length) : Fin m :=
  (sortedReqList R)[idx.1]'idx.2

/-- End position (in `Fin m`) of the `idx`-th gap. -/
def cycleGapStop {m : ℕ} (R : Finset (Fin m)) (hR : R.Nonempty)
    (idx : Fin (sortedReqList R).length) : Fin m :=
  (sortedReqList R)[(idx.1 + 1) % (sortedReqList R).length]'(Nat.mod_lt _ (by
    rw [sortedReqList_length]; exact Finset.card_pos.mpr hR))

/-- List function on the `idx`-th gap. -/
def cycleGapLists {C : Type*} {m : ℕ} (hm : 2 ≤ m) (L : Fin m → Finset C) (R : Finset (Fin m))
    (hR : R.Nonempty) (idx : Fin (sortedReqList R).length) :
    Fin (cycleGapLen R hR idx) → Finset C :=
  fun j => L ⟨((cycleGapStart R idx).1 + j.1) % m, Nat.mod_lt _ (by omega)⟩

/-- All gaps on the cycle `(m, L, R, req)` are rigid. -/
def CycleAllGapsRigid {C : Type*} {m : ℕ} (hm : 2 ≤ m) (L : Fin m → Finset C) (R : Finset (Fin m))
    (hR : R.Nonempty) (req : Fin m → C) : Prop :=
  ∀ idx : Fin (sortedReqList R).length,
    IsRigidGap (cycleGapLen R hR idx) (cycleGapLists hm L R hR idx)
      (req (cycleGapStart R idx)) (req (cycleGapStop R hR idx))

/-- Number of changes in the cyclic sequence of request colours on `R`. -/
def cycleChangeCount {C : Type*} [DecidableEq C] {m : ℕ} (R : Finset (Fin m)) (hR : R.Nonempty)
    (req : Fin m → C) : ℕ :=
  (Finset.univ.filter (fun idx : Fin (sortedReqList R).length =>
    req (cycleGapStart R idx) ≠ req (cycleGapStop R hR idx))).card

/-- Exact parity condition on a single directed cycle `D` with respect to requesting vertices `R`
and request colours `req`. -/
def CyclePassesParityTest {V E C : Type*} [DecidableEq V] [DecidableEq C]
    (G : Multigraph V E) (F : Finset E) (L' : E → Finset C)
    (R : Finset V) (req : V → C) (D : DirectedComponent G F) (hc : D.isCycle = true) : Prop :=
  have hlen : D.vs.length = D.es.length ∧ 2 ≤ D.es.length := by
    have := D.len_spec; simp [hc] at this; exact this
  let RD : Finset (Fin D.es.length) := Finset.univ.filter (fun i => D.vs[i.1]'(by omega) ∈ R)
  ∀ (hRD : RD.Nonempty),
    CycleAllGapsRigid hlen.2 (fun i => L' (D.es[i.1]'i.2)) RD hRD (fun i => req (D.vs[i.1]'(by omega))) →
    cycleChangeCount RD hRD (fun i => req (D.vs[i.1]'(by omega))) % 2 = 0

/-- Contact adjacency between marked edges: two marked edges are adjacent in the contact
graph if some edge of `F` joins an endpoint of one to an endpoint of the other. -/
def ContactAdj {V E C : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]
    (G : Multigraph V E) (L : E → Finset C) (N : Finset E)
    (O : OrientedSubgraph G (Finset.univ \ N)) (m₁ m₂ : E) : Prop :=
  IsMarkedEdge G L N O m₁ ∧ IsMarkedEdge G L N O m₂ ∧
    ∃ e ∈ Finset.univ \ N, ∃ u v, G.ends e = s(u, v) ∧ G.Inc u m₁ ∧ G.Inc v m₂

/-! ### Section 49 (`CClass`, `CClassTheta`, `tentPre`) -/

/-- The class `𝒞` of active unmarked edges `u` with `|X \ L(u)| = 1`. -/
def CClass {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]
    (G : Multigraph V E) (L : E → Finset C) (N : Finset E)
    (O : OrientedSubgraph G (Finset.univ \ N)) (X : Finset C) : Finset E :=
  Finset.univ.filter (fun u => IsActiveUnmarked G L N O u ∧ (X \ L u).card = 1)

/-- The subclass `𝒞_θ` of active unmarked edges `u` with `X \ L(u) = {θ}`. -/
def CClassTheta {V E C : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq C]
    (G : Multigraph V E) (L : E → Finset C) (N : Finset E)
    (O : OrientedSubgraph G (Finset.univ \ N)) (X : Finset C) (θ : C) : Finset E :=
  (CClass G L N O X).filter (fun u => X \ L u = {θ})

/-- Tentative precolouring `tentPre θ`: assigns `θ` to all marks and the unique colour
in `L(e) \ X` to each `e ∈ 𝒞_θ`. -/
noncomputable def tentPre {V E C : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [DecidableEq C] [Nonempty C]
    (G : Multigraph V E) (L : E → Finset C) (N : Finset E)
    (O : OrientedSubgraph G (Finset.univ \ N)) (X : Finset C) (θ : C) (e : E) : C :=
  if IsMarkedEdge G L N O e then θ
  else if h : (L e \ X).Nonempty then Classical.choose h
  else Classical.arbitrary C

/-! ### Section 48: 12-Vertex Triangle Threshold Constructions (`G12Path`, `G12Cycle`) -/

/-- The four 3-element triples from `Fin 4`. -/
def triple012 : Finset (Fin 4) := {0, 1, 2}
def triple023 : Finset (Fin 4) := {0, 2, 3}
def triple013 : Finset (Fin 4) := {0, 1, 3}
def triple123 : Finset (Fin 4) := {1, 2, 3}

/-- Edge type for the 12-vertex Hamilton-path instance: 11 path edges (`Sum.inl`) + 6 matching edges (`Sum.inr`). -/
abbrev Edge12Path := Fin 11 ⊕ Fin 6
/-- Edge type for the 12-vertex cubic Hamilton-cycle instance: 12 cycle edges (`Sum.inl`) + 6 matching edges (`Sum.inr`). -/
abbrev Edge12Cycle := Fin 12 ⊕ Fin 6

/-- Matching edge endpoints on `Fin 12`. -/
def match12Ends : Fin 6 → Fin 12 × Fin 12
  | 0 => (7, 10)
  | 1 => (4, 8)
  | 2 => (5, 11)
  | 3 => (0, 3)
  | 4 => (1, 9)
  | 5 => (2, 6)

def G12Path : Multigraph (Fin 12) Edge12Path where
  ends
    | Sum.inl i => s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)
    | Sum.inr m => s((match12Ends m).1, (match12Ends m).2)
  loopless := by
    intro e; rcases e with i | m
    · simp only [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h; dsimp at this; omega
    · fin_cases m <;> decide

def G12Cycle : Multigraph (Fin 12) Edge12Cycle where
  ends
    | Sum.inl i => s(i, ⟨(i.1 + 1) % 12, Nat.mod_lt _ (by decide)⟩)
    | Sum.inr m => s((match12Ends m).1, (match12Ends m).2)
  loopless := by
    intro e; rcases e with i | m
    · fin_cases i <;> decide
    · fin_cases m <;> decide

def N12Path : Finset Edge12Path := Finset.univ.image Sum.inr
def N12Cycle : Finset Edge12Cycle := Finset.univ.image Sum.inr

def O12Path : OrientedSubgraph G12Path (Finset.univ \ N12Path) where
  dir
    | Sum.inl i => (⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)
    | Sum.inr m => match12Ends m
  ends_eq := by intro e _; rcases e with i | m <;> rfl
  out_le_one := by decide
  in_le_one := by decide

def O12Cycle : OrientedSubgraph G12Cycle (Finset.univ \ N12Cycle) where
  dir
    | Sum.inl i => (i, ⟨(i.1 + 1) % 12, Nat.mod_lt _ (by decide)⟩)
    | Sum.inr m => match12Ends m
  ends_eq := by intro e _; rcases e with i | m <;> rfl
  out_le_one := by decide
  in_le_one := by decide

def L12Path : Edge12Path → Finset (Fin 4)
  | Sum.inl ⟨2, _⟩ => triple023
  | Sum.inl ⟨8, _⟩ => triple013
  | Sum.inl _      => triple012
  | Sum.inr ⟨3, _⟩ => triple023
  | Sum.inr ⟨4, _⟩ => triple013
  | Sum.inr ⟨5, _⟩ => triple123
  | Sum.inr _      => triple012

def L12Cycle : Edge12Cycle → Finset (Fin 4)
  | Sum.inl ⟨2, _⟩ => triple023
  | Sum.inl ⟨8, _⟩ => triple013
  | Sum.inl _      => triple012
  | Sum.inr ⟨3, _⟩ => triple023
  | Sum.inr ⟨4, _⟩ => triple013
  | Sum.inr ⟨5, _⟩ => triple123
  | Sum.inr _      => triple012

/-- Explicit colouring attaining exactly 1 bad end (`p₂ = 9`) on `G12Path`. -/
def c12PathWitness : Edge12Path → Fin 4
  | Sum.inl 0  => 2 | Sum.inl 1  => 1 | Sum.inl 2  => 0 | Sum.inl 3  => 1
  | Sum.inl 4  => 0 | Sum.inl 5  => 1 | Sum.inl 6  => 0 | Sum.inl 7  => 1
  | Sum.inl 8  => 0 | Sum.inl 9  => 1 | Sum.inl 10 => 0
  | Sum.inr 0  => 2 | Sum.inr 1  => 2 | Sum.inr 2  => 2
  | Sum.inr 3  => 3 | Sum.inr 4  => 3 | Sum.inr 5  => 2

/-- Explicit colouring attaining exactly 1 bad end (`p₂ = 9`) on `G12Cycle`. -/
def c12CycleWitness : Edge12Cycle → Fin 4
  | Sum.inl 0  => 2 | Sum.inl 1  => 1 | Sum.inl 2  => 0 | Sum.inl 3  => 1
  | Sum.inl 4  => 0 | Sum.inl 5  => 1 | Sum.inl 6  => 0 | Sum.inl 7  => 1
  | Sum.inl 8  => 0 | Sum.inl 9  => 1 | Sum.inl 10 => 0 | Sum.inl 11 => 1
  | Sum.inr 0  => 2 | Sum.inr 1  => 2 | Sum.inr 2  => 2
  | Sum.inr 3  => 3 | Sum.inr 4  => 3 | Sum.inr 5  => 2

/-! ### Section 49: Sharp `9k` Cycle and `9k + 2` Path Constructions (`GDenseCycle`, `GDensePath`) -/

/-- Vertices of the `9k`-vertex dense construction. -/
abbrev DenseCycleV (k : ℕ) := Fin k × Fin 9

/-- Edges of the `9k`-vertex dense construction. -/
abbrev DenseCycleE (k : ℕ) := (Fin k × Fin 9) ⊕ (Fin k × Fin 3) ⊕ (Fin (k / 2) × Fin 3)

def denseNextV {k : ℕ} (hk : 0 < k) (v : DenseCycleV k) : DenseCycleV k :=
  if h : v.2.1 < 8 then (v.1, ⟨v.2.1 + 1, by omega⟩)
  else (⟨(v.1.1 + 1) % k, Nat.mod_lt _ hk⟩, 0)

def denseMarkEnds (k : ℕ) (b : Fin k) : Fin 3 → DenseCycleV k × DenseCycleV k
  | 0 => ((b, 4), (b, 7))
  | 1 => ((b, 1), (b, 5))
  | 2 => ((b, 2), (b, 8))

def denseUnmarkPos : Fin 3 → Fin 9
  | 0 => 0
  | 1 => 6
  | 2 => 3

def denseUnmarkEnds {k : ℕ} (heven : k % 2 = 0) (p : Fin (k / 2)) (t : Fin 3) :
    DenseCycleV k × DenseCycleV k :=
  ((⟨2 * p.1, by omega⟩, denseUnmarkPos t), (⟨2 * p.1 + 1, by omega⟩, denseUnmarkPos t))

def GDenseCycle {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    Multigraph (DenseCycleV k) (DenseCycleE k) where
  ends
    | Sum.inl v => s(v, denseNextV hk v)
    | Sum.inr (Sum.inl (b, t)) => s((denseMarkEnds k b t).1, (denseMarkEnds k b t).2)
    | Sum.inr (Sum.inr (p, t)) => s((denseUnmarkEnds heven p t).1, (denseUnmarkEnds heven p t).2)
  loopless := by
    intro e
    rcases e with ⟨b, r⟩ | (⟨b, t⟩ | ⟨p, t⟩)
    · simp only [Sym2.mk_isDiag_iff, denseNextV]
      split_ifs with hr
      · intro h; have := congrArg (fun x : DenseCycleV k => x.2.1) h; dsimp at this; omega
      · intro h; have := congrArg (fun x : DenseCycleV k => x.2.1) h; dsimp at this; omega
    · fin_cases t <;> simp [denseMarkEnds]
    · simp only [Sym2.mk_isDiag_iff, denseUnmarkEnds]
      intro h; have := congrArg (fun x : DenseCycleV k => x.1.1) h; dsimp at this; omega

def NDenseCycle (k : ℕ) : Finset (DenseCycleE k) :=
  Finset.univ.filter (fun e => e.isRight)

def ODenseCycle {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    OrientedSubgraph (GDenseCycle hk heven) (Finset.univ \ NDenseCycle k) where
  dir
    | Sum.inl v => (v, denseNextV hk v)
    | Sum.inr (Sum.inl (b, t)) => denseMarkEnds k b t
    | Sum.inr (Sum.inr (p, t)) => denseUnmarkEnds heven p t
  ends_eq := by
    intro e _; rcases e with v | (⟨b, t⟩ | ⟨p, t⟩) <;> rfl
  out_le_one := by
    intro v; rw [Finset.card_le_one]
    intro e₁ h₁ e₂ h₂
    rw [Finset.mem_filter] at h₁ h₂
    rcases e₁ with v₁ | _ <;> rcases e₂ with v₂ | _
    · simp only at h₁ h₂; rw [h₁.2, h₂.2]
    · simp [NDenseCycle] at h₂
    · simp [NDenseCycle] at h₁
    · simp [NDenseCycle] at h₁
  in_le_one := by
    intro v; rw [Finset.card_le_one]
    intro e₁ h₁ e₂ h₂
    rw [Finset.mem_filter] at h₁ h₂
    rcases e₁ with ⟨b₁, r₁⟩ | _ <;> rcases e₂ with ⟨b₂, r₂⟩ | _
    · simp only [denseNextV] at h₁ h₂
      have heq := h₁.2.trans h₂.2.symm
      split_ifs at heq with hr1 hr2 hr2
      · have hb : b₁ = b₂ := congrArg Prod.fst heq
        have hr : r₁ = r₂ := Fin.ext (by have := congrArg (fun x : DenseCycleV k => x.2.1) heq; dsimp at this; omega)
        rw [hb, hr]
      · exfalso; have := congrArg (fun x : DenseCycleV k => x.2.1) heq; dsimp at this; omega
      · exfalso; have := congrArg (fun x : DenseCycleV k => x.2.1) heq; dsimp at this; omega
      · have hr : r₁ = r₂ := Fin.ext (by omega)
        have hbmod : (b₁.1 + 1) % k = (b₂.1 + 1) % k := congrArg (fun x : DenseCycleV k => x.1.1) heq
        have hb : b₁ = b₂ := Fin.ext (by
          by_cases h1 : b₁.1 + 1 = k <;> by_cases h2 : b₂.1 + 1 = k
          · omega
          · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hbmod; omega
          · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hbmod; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hbmod; omega)
        rw [hb, hr]
    · simp [NDenseCycle] at h₂
    · simp [NDenseCycle] at h₁
    · simp [NDenseCycle] at h₁

def LDenseCycle (k : ℕ) : DenseCycleE k → Finset (Fin 4)
  | Sum.inl (_, r) => if r.1 = 8 then triple023 else if r.1 = 5 then triple013 else triple012
  | Sum.inr (Sum.inl _) => triple012
  | Sum.inr (Sum.inr (_, 0)) => triple023
  | Sum.inr (Sum.inr (_, 1)) => triple013
  | Sum.inr (Sum.inr (_, 2)) => triple123

def cDenseCycleWitness (k : ℕ) : DenseCycleE k → Fin 4
  | Sum.inl (_, r)      => if r.1 = 8 then 3 else if r.1 % 2 = 0 then 1 else 0
  | Sum.inr (Sum.inl _) => 2
  | Sum.inr (Sum.inr (_, 0)) => 2
  | Sum.inr (Sum.inr (_, 1)) => 3
  | Sum.inr (Sum.inr (_, 2)) => 2

/-- Vertices of the `9k + 2` dense Hamilton path construction. -/
abbrev DensePathV (k : ℕ) := Bool ⊕ (Fin k × Fin 9)

/-- Edges of the `9k + 2` dense Hamilton path construction. -/
abbrev DensePathE (k : ℕ) :=
  (Unit ⊕ (Fin k × Fin 9)) ⊕ (Unit ⊕ (Fin k × Fin 3) ⊕ (Fin (k / 2) × Fin 3))

def densePathNextV {k : ℕ} (hk : 0 < k) (v : Fin k × Fin 9) : DensePathV k :=
  if h : v.2.1 < 8 then Sum.inr (v.1, ⟨v.2.1 + 1, by omega⟩)
  else if h2 : v.1.1 + 1 < k then Sum.inr (⟨v.1.1 + 1, h2⟩, 0)
  else Sum.inl true

def densePathMarkEnds (k : ℕ) (b : Fin k) (t : Fin 3) : DensePathV k × DensePathV k :=
  (Sum.inr (denseMarkEnds k b t).1, Sum.inr (denseMarkEnds k b t).2)

def densePathUnmarkEnds {k : ℕ} (heven : k % 2 = 0) (p : Fin (k / 2)) (t : Fin 3) :
    DensePathV k × DensePathV k :=
  (Sum.inr (denseUnmarkEnds heven p t).1, Sum.inr (denseUnmarkEnds heven p t).2)

def GDensePath {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    Multigraph (DensePathV k) (DensePathE k) where
  ends
    | Sum.inl (Sum.inl ()) => s(Sum.inl false, Sum.inr (⟨0, hk⟩, 0))
    | Sum.inl (Sum.inr v)  => s(Sum.inr v, densePathNextV hk v)
    | Sum.inr (Sum.inl ()) => s(Sum.inl false, Sum.inl true)
    | Sum.inr (Sum.inr (Sum.inl (b, t))) => s((densePathMarkEnds k b t).1, (densePathMarkEnds k b t).2)
    | Sum.inr (Sum.inr (Sum.inr (p, t))) => s((densePathUnmarkEnds heven p t).1, (densePathUnmarkEnds heven p t).2)
  loopless := by
    intro e
    rcases e with (⟨⟩ | ⟨b, r⟩) | (⟨⟩ | (⟨b, t⟩ | ⟨p, t⟩))
    · simp
    · simp only [Sym2.mk_isDiag_iff, densePathNextV]
      by_cases hr : r.1 < 8
      · simp only [hr, ↓reduceDIte]
        intro h; injection h with h'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h'; dsimp at this; omega
      · simp only [hr, ↓reduceDIte]
        by_cases hb : b.1 + 1 < k
        · simp only [hb, ↓reduceDIte]
          intro h; injection h with h'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h'; dsimp at this; omega
        · simp [hb]
    · simp
    · fin_cases t <;> simp [densePathMarkEnds, denseMarkEnds]
    · simp only [Sym2.mk_isDiag_iff, densePathUnmarkEnds, denseUnmarkEnds]
      intro h; injection h with h'; have := congrArg (fun x : Fin k × Fin 9 => x.1.1) h'; dsimp at this; omega

def NDensePath (k : ℕ) : Finset (DensePathE k) :=
  Finset.univ.filter (fun e => e.isRight)

def ODensePath {k : ℕ} (hk : 0 < k) (heven : k % 2 = 0) :
    OrientedSubgraph (GDensePath hk heven) (Finset.univ \ NDensePath k) where
  dir
    | Sum.inl (Sum.inl ()) => (Sum.inl false, Sum.inr (⟨0, hk⟩, 0))
    | Sum.inl (Sum.inr v)  => (Sum.inr v, densePathNextV hk v)
    | Sum.inr (Sum.inl ()) => (Sum.inl false, Sum.inl true)
    | Sum.inr (Sum.inr (Sum.inl (b, t))) => densePathMarkEnds k b t
    | Sum.inr (Sum.inr (Sum.inr (p, t))) => densePathUnmarkEnds heven p t
  ends_eq := by
    intro e _; rcases e with (⟨⟩ | v) | (⟨⟩ | (⟨b, t⟩ | ⟨p, t⟩)) <;> rfl
  out_le_one := by
    intro v; rw [Finset.card_le_one]
    intro e₁ h₁ e₂ h₂
    rw [Finset.mem_filter] at h₁ h₂
    rcases e₁ with (⟨⟩ | v₁) | _ <;> rcases e₂ with (⟨⟩ | v₂) | _
    · rfl
    · exfalso; have := h₁.2.trans h₂.2.symm; simp at this
    · simp [NDensePath] at h₂
    · exfalso; have := h₁.2.trans h₂.2.symm; simp at this
    · have := h₁.2.trans h₂.2.symm; injection this with h; rw [h]
    · simp [NDensePath] at h₂
    · simp [NDensePath] at h₁
    · simp [NDensePath] at h₁
    · simp [NDensePath] at h₁
  in_le_one := by
    intro v; rw [Finset.card_le_one]
    intro e₁ h₁ e₂ h₂
    rw [Finset.mem_filter] at h₁ h₂
    rcases e₁ with (⟨⟩ | ⟨b₁, r₁⟩) | _ <;> rcases e₂ with (⟨⟩ | ⟨b₂, r₂⟩) | _
    · rfl
    · exfalso; have heq := h₁.2.trans h₂.2.symm
      simp only [densePathNextV] at heq
      by_cases hr2 : r₂.1 < 8
      · simp only [hr2, ↓reduceDIte] at heq; injection heq with h'
        have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h'; dsimp at this; omega
      · simp only [hr2, ↓reduceDIte] at heq
        by_cases hb2 : b₂.1 + 1 < k
        · simp only [hb2, ↓reduceDIte] at heq; injection heq with h'
          have := congrArg (fun x : Fin k × Fin 9 => x.1.1) h'; dsimp at this; omega
        · simp [hb2] at heq
    · simp [NDensePath] at h₂
    · exfalso; have heq := h₁.2.trans h₂.2.symm
      simp only [densePathNextV] at heq
      by_cases hr1 : r₁.1 < 8
      · simp only [hr1, ↓reduceDIte] at heq; injection heq with h'
        have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h'; dsimp at this; omega
      · simp only [hr1, ↓reduceDIte] at heq
        by_cases hb1 : b₁.1 + 1 < k
        · simp only [hb1, ↓reduceDIte] at heq; injection heq with h'
          have := congrArg (fun x : Fin k × Fin 9 => x.1.1) h'; dsimp at this; omega
        · simp [hb1] at heq
    · have heq := h₁.2.trans h₂.2.symm
      simp only [densePathNextV] at heq
      by_cases hr1 : r₁.1 < 8 <;> by_cases hr2 : r₂.1 < 8 <;> simp only [hr1, hr2, ↓reduceDIte] at heq
      · injection heq with h'
        have hb : b₁ = b₂ := congrArg Prod.fst h'
        have hr : r₁ = r₂ := Fin.ext (by have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h'; dsimp at this; omega)
        rw [hb, hr]
      · exfalso; by_cases hb2 : b₂.1 + 1 < k <;> simp only [hb2, ↓reduceDIte] at heq
        · injection heq with h'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h'; dsimp at this; omega
        · simp at heq
      · exfalso; by_cases hb1 : b₁.1 + 1 < k <;> simp only [hb1, ↓reduceDIte] at heq
        · injection heq with h'; have := congrArg (fun x : Fin k × Fin 9 => x.2.1) h'; dsimp at this; omega
        · simp at heq
      · by_cases hb1 : b₁.1 + 1 < k <;> by_cases hb2 : b₂.1 + 1 < k <;> simp only [hb1, hb2, ↓reduceDIte] at heq
        · injection heq with h'
          have hb : b₁ = b₂ := Fin.ext (by have := congrArg (fun x : Fin k × Fin 9 => x.1.1) h'; dsimp at this; omega)
          have hr : r₁ = r₂ := Fin.ext (by omega)
          rw [hb, hr]
        · simp at heq
        · simp at heq
        · have hb : b₁ = b₂ := Fin.ext (by omega)
          have hr : r₁ = r₂ := Fin.ext (by omega)
          rw [hb, hr]
    · simp [NDensePath] at h₂
    · simp [NDensePath] at h₁
    · simp [NDensePath] at h₁
    · simp [NDensePath] at h₁

def LDensePath (k : ℕ) : DensePathE k → Finset (Fin 4)
  | Sum.inl (Sum.inl ()) => triple023
  | Sum.inl (Sum.inr (b, r)) =>
      if r.1 = 8 then (if b.1 + 1 < k then triple023 else triple012)
      else if r.1 = 5 then triple013 else triple012
  | Sum.inr (Sum.inl ()) => triple012
  | Sum.inr (Sum.inr (Sum.inl _)) => triple012
  | Sum.inr (Sum.inr (Sum.inr (_, 0))) => triple023
  | Sum.inr (Sum.inr (Sum.inr (_, 1))) => triple013
  | Sum.inr (Sum.inr (Sum.inr (_, 2))) => triple123

def cDensePathWitness (k : ℕ) : DensePathE k → Fin 4
  | Sum.inl (Sum.inl ()) => 3
  | Sum.inl (Sum.inr (b, r)) =>
      if r.1 = 8 then (if b.1 + 1 < k then 3 else 1)
      else if r.1 % 2 = 0 then 1 else 0
  | Sum.inr (Sum.inl ()) => 2
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr (_, 0))) => 2
  | Sum.inr (Sum.inr (Sum.inr (_, 1))) => 3
  | Sum.inr (Sum.inr (Sum.inr (_, 2))) => 2

end LocalListEdgeColouring
