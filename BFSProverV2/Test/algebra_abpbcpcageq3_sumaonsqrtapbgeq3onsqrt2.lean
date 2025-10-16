import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem algebra_abpbcpcageq3_sumaonsqrtapbgeq3onsqrt2
  (a b c : ℝ)
  (h₀ : 0 < a ∧ 0 < b ∧ 0 < c)
  (h₁ : 3 ≤ a * b + b * c + c * a) :
  3 / Real.sqrt 2 ≤ a / Real.sqrt (a + b) + b / Real.sqrt (b + c) + c / Real.sqrt (c + a) := by

  have h_p_sq_expand : (a + b + c)^2 = a^2 + b^2 + c^2 + 2 * (a * b + b * c + c * a)
  repeat (rw [pow_two]; ring)

  have h_p_sq_ge_3q : (a + b + c)^2 ≥ 3 * (a * b + b * c + c * a)
  nlinarith [sq_nonneg (b  - c), sq_nonneg (c - a), sq_nonneg (a - b )]

  have h_p_sq_ge_9 : (a + b + c)^2 ≥ 3 * 3
  nlinarith

  have h_p_ge_3 : 3 ≤ a + b + c
  nlinarith [sq_nonneg <| a + b + c,
    h_p_sq_ge_9]

  have h_S_rewritten : a / Real.sqrt (a + b) + b / Real.sqrt (b + c) + c / Real.sqrt (c + a) = a^2 / (a * Real.sqrt (a + b)) + b^2 / (b * Real.sqrt (b + c)) + c^2 / (c * Real.sqrt (c + a))
  cases' h₀ with h₀a h₀b h₀c
  aesop <;> (field_simp [mul_comm]) <;>
  ring

  have h_sum_of_squares_nonneg : (a * (b * Real.sqrt (b + c)) - b * (a * Real.sqrt (a + b)))^2 / ((a * Real.sqrt (a + b)) * (b * Real.sqrt (b + c))) + (a * (c * Real.sqrt (c + a)) - c * (a * Real.sqrt (a + b)))^2 / ((a * Real.sqrt (a + b)) * (c * Real.sqrt (c + a))) + (b * (c * Real.sqrt (c + a)) - c * (b * Real.sqrt (b + c)))^2 / ((b * Real.sqrt (b + c)) * (c * Real.sqrt (c + a))) ≥ 0
  have h_sum_nonneg : (0 : ℝ) ≤ (a * (b * √(b + c)) - b * (a * √(a + b))) ^ 2 / (a * √(a + b) * (b * √(b + c))) +
                      (a * (c * √(c + a)) - c * (a * √(a + b))) ^ 2 / (a * √(a + b) * (c * √(c + a))) +
                    (b * (c * √(c + a)) - c * (b * √(b + c))) ^ 2 / (b * √(b + c) * (c * √(c + a)))
  apply add_nonneg
  apply add_nonneg <;> apply div_nonneg <;> try positivity
  (
    exact mul_nonneg (mul_nonneg h₀.1.le (Real.sqrt_nonneg (a + b))) (mul_nonneg h₀.2.1.le (Real.sqrt_nonneg (b + c))) )
  exact by apply mul_nonneg (mul_nonneg h₀.1.le (Real.sqrt_nonneg (a + b))) (mul_nonneg h₀.2.2.le (Real.sqrt_nonneg (c + a)))
  apply div_nonneg
  nlinarith
  exact mul_nonneg (mul_nonneg h₀.2.1.le (sqrt_nonneg (b + c))) (mul_nonneg h₀.2.2.le (sqrt_nonneg (c + a)))
  nlinarith [h₀.1, h₀.2.1, h₀.2.2]

  have h_identity : (a * Real.sqrt (a + b) + b * Real.sqrt (b + c) + c * Real.sqrt (c + a)) * (a^2 / (a * Real.sqrt (a + b)) + b^2 / (b * Real.sqrt (b + c)) + c^2 / (c * Real.sqrt (c + a))) - (a + b + c)^2 = (a * (b * Real.sqrt (b + c)) - b * (a * Real.sqrt (a + b)))^2 / ((a * Real.sqrt (a + b)) * (b * Real.sqrt (b + c))) + (a * (c * Real.sqrt (c + a)) - c * (a * Real.sqrt (a + b)))^2 / ((a * Real.sqrt (a + b)) * (c * Real.sqrt (c + a))) + (b * (c * Real.sqrt (c + a)) - c * (b * Real.sqrt (b + c)))^2 / ((b * Real.sqrt (b + c)) * (c * Real.sqrt (c + a)))
  obtain ⟨ha₀, hb₀, hc₀⟩ := h₀
  field_simp [mul_comm,
  sqrt_ne_zero'.mpr ha₀,
  sqrt_ne_zero'.mpr hb₀, sqrt_ne_zero'.mpr hc₀] <;> ring

  have h_diff_nonneg : (a * Real.sqrt (a + b) + b * Real.sqrt (b + c) + c * Real.sqrt (c + a)) * (a^2 / (a * Real.sqrt (a + b)) + b^2 / (b * Real.sqrt (b + c)) + c^2 / (c * Real.sqrt (c + a))) - (a + b + c)^2 ≥ 0
  calc
      _ = _ := h_identity
      _ ≥ _ := h_sum_of_squares_nonneg

  have h_titu_ineq : a^2 / (a * Real.sqrt (a + b)) + b^2 / (b * Real.sqrt (b + c)) + c^2 / (c * Real.sqrt (c + a)) ≥ (a + b + c)^2 / (a * Real.sqrt (a + b) + b * Real.sqrt (b + c) + c * Real.sqrt (c + a))
  rw [ge_iff_le]
  have h_denom_add_pos : 0 < a * √(a + b) + b * √(b + c) + c * √(c + a)
  obtain ⟨h_a_pos, h_b_pos, h_c_pos⟩ := h₀
  positivity
  rw [div_le_iff h_denom_add_pos]
  linarith

  have h_S_ge_p_sq_div_D : a / Real.sqrt (a + b) + b / Real.sqrt (b + c) + c / Real.sqrt (c + a) ≥ (a + b + c)^2 / (a * Real.sqrt (a + b) + b * Real.sqrt (b + c) + c * Real.sqrt (c + a))
  case _ =>
    rw [h_S_rewritten]
    exact h_titu_ineq

  have h_sum_of_squares_nonneg : (Real.sqrt a * (Real.sqrt b * Real.sqrt (b + c)) - Real.sqrt b * (Real.sqrt a * Real.sqrt (a + b)))^2 + (Real.sqrt a * (Real.sqrt c * Real.sqrt (c + a)) - Real.sqrt c * (Real.sqrt a * Real.sqrt (a + b)))^2 + (Real.sqrt b * (Real.sqrt c * Real.sqrt (c + a)) - Real.sqrt c * (Real.sqrt b * Real.sqrt (b + c)))^2 ≥ 0
  apply add_nonneg (add_nonneg (by positivity) (by positivity)) (by positivity)

  have h_identity : (a + b + c) * (a * (a + b) + b * (b + c) + c * (c + a)) - (a * Real.sqrt (a + b) + b * Real.sqrt (b + c) + c * Real.sqrt (c + a))^2 = (Real.sqrt a * (Real.sqrt b * Real.sqrt (b + c)) - Real.sqrt b * (Real.sqrt a * Real.sqrt (a + b)))^2 + (Real.sqrt a * (Real.sqrt c * Real.sqrt (c + a)) - Real.sqrt c * (Real.sqrt a * Real.sqrt (a + b)))^2 + (Real.sqrt b * (Real.sqrt c * Real.sqrt (c + a)) - Real.sqrt c * (Real.sqrt b * Real.sqrt (b + c)))^2
  ring_nf
  rw [← sub_eq_zero]
  iterate (rw [Real.sq_sqrt (by linarith)]; ring)

  have h_diff_nonneg : (a + b + c) * (a * (a + b) + b * (b + c) + c * (c + a)) - (a * Real.sqrt (a + b) + b * Real.sqrt (b + c) + c * Real.sqrt (c + a))^2 ≥ 0
  linarith

  have h_D_sq_le_by_CS : (a * Real.sqrt (a + b) + b * Real.sqrt (b + c) + c * Real.sqrt (c + a))^2 ≤ (a + b + c) * (a * (a + b) + b * (b + c) + c * (c + a))
  linarith

  have h_D_denom_sum_in_p_q : a * (a + b) + b * (b + c) + c * (c + a) = (a + b + c)^2 - (a * b + b * c + c * a)
  ring

  have h_D_sq_upper_bound : (a * Real.sqrt (a + b) + b * Real.sqrt (b + c) + c * Real.sqrt (c + a))^2 ≤ (a + b + c) * ((a + b + c)^2 - (a * b + b * c + c * a))
  simpa [h_D_denom_sum_in_p_q] using h_D_sq_le_by_CS

  have h_middle : (a / Real.sqrt (a + b) + b / Real.sqrt (b + c) + c / Real.sqrt (c + a))^2 ≥ ((a + b + c)^2)^2 / (a * Real.sqrt (a + b) + b * Real.sqrt (b + c) + c * Real.sqrt (c + a))^2
  have hx : 0 < a * √(a + b) + b * √(b + c) + c * √(c + a)
  try apply add_pos
  (
  apply add_pos_of_pos_of_nonneg
  )
  exact mul_pos h₀.1 (Real.sqrt_pos.mpr (by linarith))
  exact mul_nonneg (by linarith) (Real.sqrt_nonneg (b + c))
  apply mul_pos (h₀.2.2) (Real.sqrt_pos.2 (by linarith))
  calc _ ≥ ((a + b + c) ^ 2 / (a * √(a + b) + b * √(b+ c) + c * √(c + a))) ^2 := by gcongr
      _ = _ := by field_simp

  have h_S_sq_ge : (a / Real.sqrt (a + b) + b / Real.sqrt (b + c) + c / Real.sqrt (c + a))^2 ≥ ((a + b + c)^2)^2 / ((a + b + c) * ((a + b + c)^2 - (a * b + b * c + c * a)))
  refine _root_.trans h_middle ?_
  gcongr
  apply pow_pos
  try apply_rules [add_pos, mul_pos, Real.sqrt_pos_of_pos] <;> aesop

  have h_equal : ((a + b + c)^2)^2 / (a + b + c) = (a + b + c)^3
  by_cases hK3122420 : a + b + c = 0  <;> field_simp [hK3122420] <;> ring1

  have h_S_sq_ge_simplified : (a / Real.sqrt (a + b) + b / Real.sqrt (b + c) + c / Real.sqrt (c + a))^2 ≥ (a + b + c)^3 / ((a + b + c)^2 - (a * b + b * c + c * a))
  convert h_S_sq_ge using 1
  field_simp [← h_equal, mul_comm, h₀.1.ne.symm, h₀.2.1.ne.symm, h₀.2.2.ne.symm]

  have h_target_sq : (3 / Real.sqrt 2)^2 = (9 : ℝ) / 2
  norm_num [mul_pow]

  have h_final_poly_is_nonneg : 0 ≤ ((a + b + c) - 3)^2 * (2 * (a + b + c) + 3)
  exact mul_nonneg (sq_nonneg (a + b + c - 3)) (by linarith)

  have h_poly_factorization : 2 * (a + b + c)^3 - 9 * (a + b + c)^2 + 27 = ((a + b + c) - 3)^2 * (2 * (a + b + c) + 3)
  ring

  have h_final_poly : 0 ≤ 2 * (a + b + c)^3 - 9 * (a + b + c)^2 + 27
  linarith

  have h_ineq_poly_form : 0 ≤ 2 * (a + b + c)^3 - 9 * (a + b + c)^2 + 9 * (a * b + b * c + c * a)
  linarith

  have h_ineq_cross_mul : 2 * (a + b + c)^3 ≥ 9 * ((a + b + c)^2 - (a * b + b * c + c * a))
  linarith

  have h_p_sq_minus_q_pos : 0 < (a + b + c)^2 - (a * b + b * c + c * a)
  nlinarith only [h₁, h_p_sq_ge_3q]

  have h_sufficient_ineq : (a + b + c)^3 / ((a + b + c)^2 - (a * b + b * c + c * a)) ≥ (9 : ℝ) / 2
  exact (div_le_div_iff (by positivity) h_p_sq_minus_q_pos).mpr (by linarith)

  have h_final : (a / Real.sqrt (a + b) + b / Real.sqrt (b + c) + c / Real.sqrt (c + a))^2 ≥ (9 : ℝ) / 2
  calc
    (a / Real.sqrt (a + b) + b / Real.sqrt (b + c) + c / Real.sqrt (c + a)) ^ 2
  = _ := by rfl
    _ ≥ (a + b + c) ^ 3 / (((a + b + c) ^ 2) - (a * b + b * c + c * a)) := by exact h_S_sq_ge_simplified
    _ ≥ 9 / 2 := by exact h_sufficient_ineq

  have ha_ge : 0 ≤ a / √(a + b) + b / √(b + c) + c / √(c + a)
  refine' add_nonneg (add_nonneg _ _) _ <;>
  (
    refine div_nonneg (by linarith) (Real.sqrt_nonneg _)
  )

  all_goals apply le_of_pow_le_pow_left two_ne_zero (by positivity)
  norm_num [h_target_sq, h_final]
