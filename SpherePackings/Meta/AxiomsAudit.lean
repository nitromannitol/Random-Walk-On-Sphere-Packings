import SpherePackings.MainTheorems
import SpherePackings.Support.Voronoi.RadiusTwoCounterexample

/-!
# Axiom audit of the main results and radius-two bounds

Prints the axioms of the main theorems and radius-two results; `tools/check_axioms.py` checks
every registered statement.
-/

#print axioms SpherePackings.theorem_A
#print axioms SpherePackings.theorem_B_a
#print axioms SpherePackings.theorem_B_b
#print axioms SpherePackings.prop_1_1
#print axioms SpherePackings.prop_1_1_theorems_A_B
#print axioms SpherePackings.voronoi_tilings_theoremAB_of_local_poisson
#print axioms SpherePackings.theorem_6_1
#print axioms SpherePackings.theorem_4_1
#print axioms SpherePackings.Voronoi.geometric_constraint_outer_two
#print axioms SpherePackings.Voronoi.geometric_constraint_outer_two_counterexample
