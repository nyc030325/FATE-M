import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2002_p1 (f : ℂ → ℂ) (h₀ : ∀ x, f x = (2 * x + 3) * (x - 4) + (2 * x + 3) * (x - 6))
  (h₁ : Fintype (f ⁻¹' {0})) : (∑ y in (f ⁻¹' {0}).toFinset, y) = 7 / 2 := by

  apply eq_of_sub_eq_zero
  have ht : f ⁻¹' {0} = {-(3 / 2 : ℂ), 5}
  aesop (add simp [Set.ext_iff])
  any_goals field_simp [or_iff_not_imp_left, *]
  all_goals (try norm_num)
  exact fun hyp => mul_right_cancel₀ (sub_ne_zero_of_ne hyp) <| by linear_combination (a / 2)