-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LocalListEdgeColouring.Statements

/-!
# Public Axiom Audit

Prints the elaborated type and exact axiom dependencies for all 16 compared theorems exported by
`LocalListEdgeColouring.Statements`. Every theorem uses only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

#check @LocalListEdgeColouring.Paper.theorem_3_1_distinct_three_colorable
#print axioms LocalListEdgeColouring.Paper.theorem_3_1_distinct_three_colorable

#check @LocalListEdgeColouring.Paper.theorem_3_1_distinct_bridgeless_cubic
#print axioms LocalListEdgeColouring.Paper.theorem_3_1_distinct_bridgeless_cubic

#check @LocalListEdgeColouring.Paper.lemma_3_2_path_runs
#print axioms LocalListEdgeColouring.Paper.lemma_3_2_path_runs

#check @LocalListEdgeColouring.Paper.lemma_3_2_cycle_runs
#print axioms LocalListEdgeColouring.Paper.lemma_3_2_cycle_runs

#check @LocalListEdgeColouring.Paper.theorem_3_3_union
#print axioms LocalListEdgeColouring.Paper.theorem_3_3_union

#check @LocalListEdgeColouring.Paper.theorem_4_1_directions
#print axioms LocalListEdgeColouring.Paper.theorem_4_1_directions

#check @LocalListEdgeColouring.Paper.lemma_10_1_unique_failing_pattern
#print axioms LocalListEdgeColouring.Paper.lemma_10_1_unique_failing_pattern

#check @LocalListEdgeColouring.Paper.proposition_47_1_requests
#print axioms LocalListEdgeColouring.Paper.proposition_47_1_requests

#check @LocalListEdgeColouring.Paper.corollary_47_2_slots
#print axioms LocalListEdgeColouring.Paper.corollary_47_2_slots

#check @LocalListEdgeColouring.Paper.proposition_48_1_twelve_path
#print axioms LocalListEdgeColouring.Paper.proposition_48_1_twelve_path

#check @LocalListEdgeColouring.Paper.proposition_48_1_twelve_cycle
#print axioms LocalListEdgeColouring.Paper.proposition_48_1_twelve_cycle

#check @LocalListEdgeColouring.Paper.theorem_49_1_third_theta
#print axioms LocalListEdgeColouring.Paper.theorem_49_1_third_theta

#check @LocalListEdgeColouring.Paper.theorem_49_1_third_bounds
#print axioms LocalListEdgeColouring.Paper.theorem_49_1_third_bounds

#check @LocalListEdgeColouring.Paper.corollary_49_2_smaller
#print axioms LocalListEdgeColouring.Paper.corollary_49_2_smaller

#check @LocalListEdgeColouring.Paper.proposition_49_3_dense_cycle
#print axioms LocalListEdgeColouring.Paper.proposition_49_3_dense_cycle

#check @LocalListEdgeColouring.Paper.proposition_49_3_dense_path
#print axioms LocalListEdgeColouring.Paper.proposition_49_3_dense_path
