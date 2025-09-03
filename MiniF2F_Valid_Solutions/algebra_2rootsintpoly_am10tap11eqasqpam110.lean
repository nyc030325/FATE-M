import Mathlib
open BigOperators Real Nat Topology

theorem algebra_2rootsintpoly_am10tap11eqasqpam110 (a : ℂ) :
    (a - 10) * (a + 11) = a ^ 2 + a - 110 := by

  cases' a with a_re a_im <;>
  simp [sq, sub_eq_add_neg] <;>
  ring