import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem imo_1977_p5 (a b q r : ℕ) (h₀ : r < a + b) (h₁ : a ^ 2 + b ^ 2 = (a + b) * q + r)
(h₂ : q ^ 2 + r = 1977) :
abs ((a : ℤ) - 22) = 15 ∧ abs ((b : ℤ) - 22) = 28 ∨
abs ((a : ℤ) - 22) = 28 ∧ abs ((b : ℤ) - 22) = 15 := by

  have h_q_sq_le_1977 : q ^ 2 ≤ 1977 := by
    calc q^2 ≤ q^2 + r := Nat.le_add_right _ _
        _ = 1977   := h₂

  have h_q_le_44 : q ≤ 44 := by
    nlinarith [(pow_nonneg (Nat.zero_le q) 2)]

  have h_a_plus_b_pos : 0 < a + b := by
    first
    | nlinarith
    | omega

  have h_apb_sq_le_2_asq_bsq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [(sq_nonneg (a - b:ℤ))]

  have h_apb_sq_le_2_q_r : (a + b) ^ 2 ≤ 2 * (q * (a + b) + r) := by
    nlinarith [h₁.symm]

  have h_apb_ineq_real : (a + b : ℝ) * ((a + b : ℝ) - 2 * (q : ℝ)) ≤ 2 * (r : ℝ) := by
    rw [← sub_nonneg]
    on_goal 1 => norm_cast
    revert h_q_le_44
    intros h_q_le_44
    simp [Int.subNatNat_eq_coe, h₀, h₂]
    first | nlinarith | norm_cast

  have h_apb_ineq_strict_real : (a + b : ℝ) * ((a + b : ℝ) - 2 * (q : ℝ)) < 2 * (a + b : ℝ) := by
    norm_cast at h₀ h₁ h₂ h_q_sq_le_1977 h_q_le_44 h_a_plus_b_pos h_apb_sq_le_2_asq_bsq h_apb_sq_le_2_q_r h_apb_ineq_real ⊢
    refine lt_of_le_of_lt h_apb_ineq_real ?_
    repeat' rw [Int.subNatNat_eq_coe] at h_apb_ineq_real
    convert_to (2 : ℝ) * r < (2 : ℝ) * ↑(a + b) <;> norm_cast at h₀ ⊢ <;> linarith

  have h_apb_lt_2q_2_real : (a + b : ℝ) < 2 * (q : ℝ) + 2 := by
    repeat' nlinarith[Nat]

  have h_apb_le_2q_1_nat : a + b ≤ 2 * q + 1 := by
    apply @Nat.le_of_lt_add_one
    all_goals try norm_cast at *

  have h_apb_gt_r : 1977 - q ^ 2 < a + b := by
    all_goals
        interval_cases q <;>
        try omega

  have h_q_poly_ineq : 1977 - q ^ 2 < 2 * q + 2 := by
    set_option tactic.skipAssignedInstances false in
          interval_cases q <;>
          norm_num at h_q_sq_le_1977 h_q_le_44 ⊢ <;>omega

  have h_q_poly_rearranged : 0 < (q : ℤ) ^ 2 + 2 * q - 1975 := by
    interval_cases q <;>
          norm_cast at * <;>
          linarith

  have h_q_ge_44 : 44 ≤ q := by
    interval_cases q <;>norm_cast at h_q_poly_rearranged

  have hq : q = 44 := by
    repeat apply le_antisymm <;> nlinarith

  have hr : r = 41 := by
    norm_num [hq, ← add_assoc] at * <;> omega

  have h_main_eq : a ^ 2 + b ^ 2 = 44 * (a + b) + 41 := by
    rw [hq, hr] at h₂ <;> nlinarith

  have h_sum_sq_eq_1009 : ((a : ℤ) - 22) ^ 2 + ((b : ℤ) - 22) ^ 2 = 1009:= by
    field_simp  [hq, hr] at * <;>
    nlinarith

  have h_1009_is_sum_of_sq : (1009 : ℤ) = 15 ^ 2 + 28 ^ 2 := by
    norm_num [h₀] at *

  have h_x_lower_bound : 0 ≤ abs ((a : ℤ) - 22) := by
    positivity

  have h_y_lower_bound : 0 ≤ abs ((b : ℤ) - 22) := by
    apply abs_nonneg

  have h_x_upper_bound : abs ((a : ℤ) - 22) ≤ 31 := by
    by_contra h_x_upper_bound
    cases abs_cases (a - 22 : Int) <;> ( try cases abs_cases (b - 22 : Int) <;> rw [h_1009_is_sum_of_sq] at h_sum_sq_eq_1009 <;> omega )
    rewrite [eq_comm] at h_sum_sq_eq_1009
    simp_all (config := {decide := true})  <;> try omega
    cases a <;> repeat' cases Nat.eq_or_lt_of_le ‹22 ≤ _› <;> simp_all (config := {decide := true})
        <;> nlinarith

  have h_y_upper_bound : abs ((b : ℤ) - 22) ≤ 31 := by
    all_goals
      simp_all [abs_le]
    exact ⟨by nlinarith ,by
      nlinarith ⟩

  have h_final_disj_abs : (abs ((a : ℤ) - 22) = 15 ∧ abs ((b : ℤ) - 22) = 28) ∨ (abs ((a : ℤ) - 22) = 28 ∧ abs ((b : ℤ) - 22) = 15) := by
    all_goals
      have hx_squared := sq_abs (a - 22 : Int)
      have hy_squared := sq_abs (b - 22 : Int)
      interval_cases h_nat : abs (a - 22 : Int) <;> interval_cases h_box : abs (b - 22 : Int) <;> omega

  try tauto
