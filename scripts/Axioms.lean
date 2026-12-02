/-
Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.
Author: Benjamin Stanley Frohman
-/
import RangeAvoidance

/-! # Axioms: `#print axioms` for every theorem of the library (run by CI). -/

#print axioms RangeAvoidanceReduction.card_str
#print axioms RangeAvoidanceReduction.exists_not_mem_range
#print axioms RangeAvoidanceReduction.AvoidSolver.nonempty
#print axioms RangeAvoidanceReduction.card_circuit
#print axioms RangeAvoidanceReduction.card_circuit_le
#print axioms RangeAvoidanceReduction.exists_injective_encoding
#print axioms RangeAvoidanceReduction.mul_le_two_pow
#print axioms RangeAvoidanceReduction.paper_encoding
#print axioms RangeAvoidanceReduction.no_circuit_computes_avoid_output
#print axioms RangeAvoidanceReduction.no_circuit_for_language
#print axioms RangeAvoidanceReduction.S2E_circuit_lower_bound
#print axioms RangeAvoidanceReduction.encoding_exists
#print axioms RangeAvoidanceReduction.S2E_circuit_lower_bound_three
#print axioms SuccinctRangeAvoidance.SuccinctAvoidSolver.nonempty
#print axioms SuccinctRangeAvoidance.eventually_poly_lt_two_pow
#print axioms SuccinctRangeAvoidance.poly_encoding_exists
#print axioms SuccinctRangeAvoidance.NP_circuit_lower_bound_from_succinct_avoid
#print axioms RangeAvoidance.Semantics.formal_claim_holds
#print axioms RangeAvoidance.Semantics.paper_of_formal
#print axioms RangeAvoidance.Semantics.formal_of_paper
#print axioms RangeAvoidance.Semantics.intended_correspondence
#print axioms RangeAvoidance.Semantics.paper_claim_holds
