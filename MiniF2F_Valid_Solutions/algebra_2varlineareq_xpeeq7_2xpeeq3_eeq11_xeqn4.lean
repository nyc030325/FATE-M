import Mathlib
open BigOperators Real Nat Topology

theorem algebra_2varlineareq_xpeeq7_2xpeeq3_eeq11_xeqn4 (x e : ℂ) (h₀ : x + e = 7)
  (h₁ : 2 * x + e = 3) : e = 11 ∧ x = -4 := by

  refine
    ⟨by apply eq_of_sub_eq_zero; linear_combination -h₁ + 2 * h₀,
      by apply eq_of_sub_eq_zero; linear_combination h₁ - h₀⟩