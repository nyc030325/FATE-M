import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem aime_1999_p11
  (m : ℚ)
  (h₀ : 0 < m)
  (h₁ : ∑ k in Finset.Icc (1 : ℕ) 35, Real.sin (5 * k * Real.pi / 180) = Real.tan (m * Real.pi / 180))
  (h₂ : (m.num:ℝ) / m.den < 90) :
  ↑m.den + m.num = 177 := by

  have h_angle_rewrite : ∀ k : ℕ, 5 * (k : ℝ) * Real.pi / 180 = (k : ℝ) * (Real.pi / 36) := by
    exact fun cs => by ring

  have h_lhs_rewritten : ∑ k in (Finset.Icc 1 35 : Finset ℕ), Real.sin (5 * (k : ℝ) * Real.pi / 180) = ∑ k in (Finset.Icc 1 35 : Finset ℕ), Real.sin ((k : ℝ) * (Real.pi / 36)) := by
    simp [h_angle_rewrite ]
  have h_sin_half_angle_nonzero : Real.sin (Real.pi / 72) ≠ 0 := by
    focus any_goals
      exact ne_of_gt (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos]))
  have h_lhs_mul_sin : (∑ k in (Finset.Icc 1 35 : Finset ℕ), Real.sin ((k : ℝ) * (Real.pi / 36))) * (2 * Real.sin (Real.pi / 72)) = ∑ k in (Finset.Icc 1 35 : Finset ℕ), 2 * Real.sin ((k : ℝ) * (Real.pi / 36)) * Real.sin (Real.pi / 72) := by
    simp [Finset.sum_mul, mul_assoc]
    push_cast <;> simp [mul_left_comm _ (sin _)]
  have h_prod_to_sum_identity : ∀ k : ℕ, 2 * Real.sin ((k : ℝ) * (Real.pi / 36)) * Real.sin (Real.pi / 72) = Real.cos (((k : ℝ) - (1 : ℝ) / 2) * (Real.pi / 36)) - Real.cos (((k : ℝ) + (1 : ℝ) / 2) * (Real.pi / 36)) := by
    simp [cos_sub_cos]
    intros k <;> ring_nf <;> norm_num <;> simp [two_mul]

  have h_sum_rewritten_with_prod_to_sum : ∑ k in (Finset.Icc 1 35 : Finset ℕ), 2 * Real.sin ((k : ℝ) * (Real.pi / 36)) * Real.sin (Real.pi / 72) = ∑ k in (Finset.Icc 1 35 : Finset ℕ), (Real.cos (((k : ℝ) - (1 : ℝ) / 2) * (Real.pi / 36)) - Real.cos (((k : ℝ) + (1 : ℝ) / 2) * (Real.pi / 36))) := by
    simp [h_prod_to_sum_identity ]

  have h_telescoping_sum_eval : ∑ k in (Finset.Icc 1 35 : Finset ℕ), (Real.cos (((k : ℝ) - (1 : ℝ) / 2) * (Real.pi / 36)) - Real.cos (((k : ℝ) + (1 : ℝ) / 2) * (Real.pi / 36))) = Real.cos (Real.pi / 72) - Real.cos (71 * Real.pi / 72) := by
    simp [Finset.sum_Icc_succ_top,
        sub_eq_add_neg, cos_add, cos_sub, mul_add]
    group <;> ring <;> norm_num1 <;> simp [← sub_eq_zero]

  have h_cos_diff_to_prod : Real.cos (Real.pi / 72) - Real.cos (71 * Real.pi / 72) = 2 * Real.sin (Real.pi / 2) * Real.sin (35 * Real.pi / 72) := by
    rw [← cos_pi_div_two_sub, ← cos_pi_div_two_sub]
    try rw [← sub_eq_zero]
    simp <;> ring
    norm_num [show Real.pi * (71 / 72 : ℝ) = Real.pi - Real.pi/72 by ring]
    ring_nf <;> try simp

  have h_sin_pi_div_2 : Real.sin (Real.pi / 2) = 1 := by
    exact sin_pi_div_two

  have h_cos_diff_simplified : Real.cos (Real.pi / 72) - Real.cos (71 * Real.pi / 72) = 2 * Real.sin (35 * Real.pi / 72) := by
    simp [h_cos_diff_to_prod, h_sin_pi_div_2] at * <;> nlinarith

  have h_lhs_mul_sin_eval : (∑ k in (Finset.Icc 1 35 : Finset ℕ), Real.sin ((k : ℝ) * (Real.pi / 36))) * (2 * Real.sin (Real.pi / 72)) = 2 * Real.sin (35 * Real.pi / 72) := by
    rw [h_lhs_mul_sin, h_sum_rewritten_with_prod_to_sum, h_telescoping_sum_eval, h_cos_diff_simplified]

  have h_sum_divided : ∑ k in (Finset.Icc 1 35 : Finset ℕ), Real.sin ((k : ℝ) * (Real.pi / 36)) = Real.sin (35 * Real.pi / 72) / Real.sin (Real.pi / 72) := by
    rw [mul_comm] at h_lhs_mul_sin_eval <;> field_simp at * <;> try nlinarith

  have h_sin_cos_identity : Real.sin (35 * Real.pi / 72) = Real.cos (Real.pi / 2 - 35 * Real.pi / 72) := by
    rw [← cos_pi_div_two_sub]

  have h_angle_subtraction : Real.pi / 2 - 35 * Real.pi / 72 = Real.pi / 72 := by
    ring

  have h_sin_eq_cos : Real.sin (35 * Real.pi / 72) = Real.cos (Real.pi / 72) := by
    rw [h_sin_cos_identity, h_angle_subtraction]

  have h_sum_as_cot : ∑ k in (Finset.Icc 1 35 : Finset ℕ), Real.sin ((k : ℝ) * (Real.pi / 36)) = Real.cos (Real.pi / 72) / Real.sin (Real.pi / 72) := by
    rw [h_sum_divided, h_sin_eq_cos]

  have h_cot_as_tan : Real.cos (Real.pi / 72) / Real.sin (Real.pi / 72) = Real.tan (Real.pi / 2 - Real.pi / 72) := by
    rw [Real.tan_eq_sin_div_cos, cos_pi_div_two_sub]
    congr 1
    rw [← Real.sin_pi_div_two_sub]

  have h_lhs_eval : ∑ k in (Finset.Icc 1 35 : Finset ℕ), Real.sin (5 * (k : ℝ) * Real.pi / 180) = Real.tan (35 * Real.pi / 72) := by
    rw [h_lhs_rewritten, h_sum_as_cot, h_cot_as_tan]
    congr 1 <;> ring_nf

  have h_tan_eq : Real.tan ((m : ℝ) * Real.pi / 180) = Real.tan (35 * Real.pi / 72) := by
    rw [← h₁, h_lhs_eval]

  have h_m_bounds : (0 : ℝ) < m ∧ (m : ℝ) < 90 := by
    norm_cast at * <;> split_ands <;> simp_all

  have h_m_angle_range : (m : ℝ) * Real.pi / 180 ∈ Set.Ioo 0 (Real.pi / 2) := by
    constructor <;> nlinarith [Real.pi_pos, Real.pi_le_four]

  have h_target_angle_range : 35 * Real.pi / 72 ∈ Set.Ioo 0 (Real.pi / 2) := by
    refine' ⟨by linarith [pi_pos], by
        linarith [pi_pos]⟩

  have h_angles_eq : (m : ℝ) * Real.pi / 180 = 35 * Real.pi / 72 := by
    rw [Set.mem_Ioo] at *
    focus all_goals apply_fun Real.arctan at h_tan_eq
    rw [arctan_tan, arctan_tan] at h_tan_eq <;> linarith

  have h_m_value_real : (m : ℝ) = 175 / 2 := by
    field_simp [mul_comm _ (π : ℝ)] at h_angles_eq <;> nlinarith [Real.pi_pos]

  have h_m_value_rat : m = (175 : ℚ) / 2 := by
    exact_mod_cast (show (m : ℝ) = (175 / 2 : ℚ) by simp [h_m_value_real])

  simp[h_m_value_rat] at * <;> norm_cast
