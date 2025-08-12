import Mathlib
import Aesop

open BigOperators Real Nat Topology Int

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Lean Parser Elab Tactic

elab "focus' " tacs:tacticSeq1Indented : tactic => do
  match tacs.raw[0] with
  | .node _ _ args =>
    for tac in args do
      if tac[0].isMissing then continue
      focus (evalTactic tac)
  | _ => unreachable!

macro "by' " tacs:tacticSeq1Indented : term =>
  `(term| by focus' $tacs)


theorem imo_1977_p5 (a b q r : ℕ) (h₀ : r < a + b) (h₁ : a ^ 2 + b ^ 2 = (a + b) * q + r)
(h₂ : q ^ 2 + r = 1977) :
abs ((a : ℤ) - 22) = 15 ∧ abs ((b : ℤ) - 22) = 28 ∨
abs ((a : ℤ) - 22) = 28 ∧ abs ((b : ℤ) - 22) = 15 := by'

  suffices h_q_sq_le_1977 : q ^ 2 ≤ 1977
  suffices h_q_le_44 : q ≤ 44
  suffices h_a_plus_b_pos : 0 < a + b
  suffices h_apb_sq_le_2_asq_bsq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2)
  suffices h_apb_sq_le_2_q_r : (a + b) ^ 2 ≤ 2 * (q * (a + b) + r)
  suffices h_apb_ineq_real : (a + b : ℝ) * ((a + b : ℝ) - 2 * (q : ℝ)) ≤ 2 * (r : ℝ)
  suffices h_apb_ineq_strict_real : (a + b : ℝ) * ((a + b : ℝ) - 2 * (q : ℝ)) < 2 * (a + b : ℝ)
  suffices h_apb_lt_2q_2_real : (a + b : ℝ) < 2 * (q : ℝ) + 2
  suffices h_apb_le_2q_1_nat : a + b ≤ 2 * q + 1
  suffices h_apb_gt_r : 1977 - q ^ 2 < a + b
  suffices h_q_poly_ineq : 1977 - q ^ 2 < 2 * q + 2
  suffices h_q_poly_rearranged : 0 < (q : ℤ) ^ 2 + 2 * q - 1975
  suffices h_q_ge_44 : 44 ≤ q
  suffices hq : q = 44
  suffices hr : r = 41
  suffices h_main_eq : a ^ 2 + b ^ 2 = 44 * (a + b) + 41
  suffices h_sum_sq_eq_1009 : ((a : ℤ) - 22) ^ 2 + ((b : ℤ) - 22) ^ 2 = 1009
  suffices h_1009_is_sum_of_sq : (1009 : ℤ) = 15 ^ 2 + 28 ^ 2
  suffices h_x_lower_bound : 0 ≤ abs ((a : ℤ) - 22)
  suffices h_y_lower_bound : 0 ≤ abs ((b : ℤ) - 22)
  suffices h_x_upper_bound : abs ((a : ℤ) - 22) ≤ 31
  suffices h_y_upper_bound : abs ((b : ℤ) - 22) ≤ 31
  suffices h_final_disj_abs : (abs ((a : ℤ) - 22) = 15 ∧ abs ((b : ℤ) - 22) = 28) ∨ (abs ((a : ℤ) - 22) = 28 ∧ abs ((b : ℤ) - 22) = 15)

  try tauto
  all_goals
    have hx_squared := sq_abs (a - 22 : Int)
    have hy_squared := sq_abs (b - 22 : Int)
    interval_cases h_nat : abs (a - 22 : Int) <;> interval_cases h_box : abs (b - 22 : Int) <;> omega
  all_goals
    simp_all [abs_le]
  exact ⟨by nlinarith ,by
    nlinarith ⟩
  by_contra h_x_upper_bound
  cases abs_cases (a - 22 : Int) <;> ( try cases abs_cases (b - 22 : Int) <;> rw [h_1009_is_sum_of_sq] at h_sum_sq_eq_1009 <;> omega )
  rewrite [eq_comm] at h_sum_sq_eq_1009
  simp_all (config := {decide := true})  <;> try omega
  cases a <;> repeat' cases Nat.eq_or_lt_of_le ‹22 ≤ _› <;> simp_all (config := {decide := true})
      <;> nlinarith
  apply abs_nonneg
  positivity
  norm_num [h₀] at *
  field_simp  [hq, hr] at * <;>
  nlinarith
  rw [hq, hr] at h₂ <;> nlinarith
  norm_num [hq, ← add_assoc] at * <;> omega
  repeat apply le_antisymm <;> nlinarith
  interval_cases q <;>norm_cast at h_q_poly_rearranged
  interval_cases q <;>
        norm_cast at * <;>
        linarith
  set_option tactic.skipAssignedInstances false in
        interval_cases q <;>
        norm_num at h_q_sq_le_1977 h_q_le_44 ⊢ <;>omega
  all_goals
      interval_cases q <;>
      try omega
  apply @Nat.le_of_lt_add_one
  all_goals try norm_cast at *
  repeat' nlinarith[Nat]
  norm_cast at h₀ h₁ h₂ h_q_sq_le_1977 h_q_le_44 h_a_plus_b_pos h_apb_sq_le_2_asq_bsq h_apb_sq_le_2_q_r h_apb_ineq_real ⊢
  refine lt_of_le_of_lt h_apb_ineq_real ?_
  repeat' rw [Int.subNatNat_eq_coe] at h_apb_ineq_real
  convert_to (2 : ℝ) * r < (2 : ℝ) * ↑(a + b) <;> norm_cast at h₀ ⊢ <;> linarith
  rw [← sub_nonneg]
  on_goal 1 => norm_cast
  revert h_q_le_44
  intros h_q_le_44
  simp [Int.subNatNat_eq_coe, h₀, h₂]
  first | nlinarith | norm_cast
  nlinarith [h₁.symm]
  nlinarith [(sq_nonneg (a - b:ℤ))]
  first
  | nlinarith
  | omega
  nlinarith [(pow_nonneg (Nat.zero_le q) 2)]
  calc q^2 ≤ q^2 + r := Nat.le_add_right _ _
      _ = 1977   := h₂
