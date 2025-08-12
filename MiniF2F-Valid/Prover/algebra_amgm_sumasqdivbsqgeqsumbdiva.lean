import Mathlib
open BigOperators Real Nat Topology

theorem algebra_amgm_sumasqdivbsqgeqsumbdiva (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) :
  a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c := by

  obtain ⟨ _ , _ , _⟩ := h₀
  field_simp [sq]
  rw [div_le_div_iff (by positivity) (by positivity)]
  nlinarith[mul_le_mul_of_nonneg_right (sq_nonneg (a^2 - b * c)) (by positivity : 0 ≤ a * b * c),
                  mul_le_mul_of_nonneg_right (sq_nonneg (b * b - a * c)) (by positivity : 0 ≤ a * b * c)
                  , mul_le_mul_of_nonneg_right (sq_nonneg (c^2 - b * a)) (by positivity : 0 ≤ a * b * c)]