import OpenProblems.Common
import OpenProblems.AbdefhjGenus7
import OpenProblems.SevenOfNineOpenOrbit
import OpenProblems.F9DegenerateMultiples

/-!
# Kernel dependency audit

Every sanity theorem should depend only on the standard Lean kernel extensions
`propext`, `Classical.choice`, `Quot.sound` (or a subset of them).
The open problems are `def … : Prop` and are printed for reference.
-/

open OpenProblems

-- Common
#print axioms OpenProblems.not_isIntSquare_of_between

-- Problem 1: ABDEFH → J, genus 7
#print axioms OpenProblems.Genus7.Hhom_symm
#print axioms OpenProblems.Genus7.Hhom_neg
#print axioms OpenProblems.Genus7.Hhom_eq_pullback
#print axioms OpenProblems.Genus7.red_DEF
#print axioms OpenProblems.Genus7.red_BEH
#print axioms OpenProblems.Genus7.red_AFH
#print axioms OpenProblems.Genus7.J_cell
#print axioms OpenProblems.Genus7.sectionSquare_magic
#print axioms OpenProblems.Genus7.sectionSquare_ABDEFH
#print axioms OpenProblems.Genus7.J_square_of_point
#print axioms OpenProblems.Genus7.trivial_points_not_on_curve
#print OpenProblems.Genus7.AbdefhjGenus7RationalPointsClassified

-- Problem 2: open 7/9 orbit ACDEFGJ
#print axioms OpenProblems.SevenOfNine.center_identity
#print axioms OpenProblems.SevenOfNine.apertureForm_imp
#print axioms OpenProblems.SevenOfNine.bremner_magic
#print axioms OpenProblems.SevenOfNine.bremner_exact_mask
#print axioms OpenProblems.SevenOfNine.known_orbit_inhabited
#print axioms OpenProblems.SevenOfNine.nearMiss_six_of_seven
#print OpenProblems.SevenOfNine.OpenSevenOfNineOrbitExists

-- Problem 3: F9 → F4+ degenerate multiples
#print axioms OpenProblems.F9.G_on_curve
#print axioms OpenProblems.F9.two_G
#print axioms OpenProblems.F9.three_G
#print axioms OpenProblems.F9.sections_at_half
#print axioms OpenProblems.F9.collapse_5P_2Q
#print axioms OpenProblems.F9.collapse_2P_R
#print axioms OpenProblems.F9.degenerate_at_G
#print axioms OpenProblems.F9.degenerate_at_neg_G
#print axioms OpenProblems.F9.secP_on_fibre
#print axioms OpenProblems.F9.secQ_on_fibre
#print axioms OpenProblems.F9.secR_on_fibre
#print OpenProblems.F9.F9DegenerateMultiplesConjecture
