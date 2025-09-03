import Mathlib
open BigOperators Real Nat Topology

theorem aime_1990_p2 :
  (52 + 6 * Real.sqrt 43) ^ ((3 : ℝ) / 2) - (52 - 6 * Real.sqrt 43) ^ ((3 : ℝ) / 2) = 828 := by

  field_simp [Real.rpow_def_of_pos] <;> norm_num
  apply sub_eq_of_eq_add
  have h₁ : 0 < 52 + 6 * Real.sqrt 43 := by positivity
  rw [Real.rpow_def_of_pos] <;> ring_nf
  field_simp [exp_half, exp_mul, exp_log]
  on_goal 1 => rw [Real.sqrt_eq_iff_sq_eq]
  repeat' positivity
  any_goals nlinarith [Real.sqrt_pos.2 (show 0 < 43 by norm_num : (43 : ℝ) > 0),
    Real.sq_sqrt (show (0 : ℝ) ≤ 43 by positivity)]
  rw [Real.exp_log] <;> ring_nf <;> norm_cast <;> norm_num
  repeat' rw [Real.sqrt]
  all_goals field_simp [← sub_pos, h₁]
  rw [Real.sqrt]
  cases le_total ((52 - √43 * 6) ^ 3) 0
  any_goals nlinarith [Real.sq_sqrt (by norm_cast : (0 : ℝ) ≤ 43), Real.sqrt_nonneg (43 : ℝ)]
  rw[ max_eq_left (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 43)])]
  norm_num [pow_three] <;> ring
  field_simp [pow_three, show √43 ^ 2 = 43 by norm_num]
  repeat' rw [Real.sqrt]
  repeat rw [max_def]; norm_num
  refine' le_antisymm _ _ <;> norm_num
  all_goals split_ifs <;> repeat' nlinarith [Real.sqrt_nonneg 43, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 43)]
  all_goals nlinarith [Real.sqrt_nonneg (140608 - √(43 : ℝ) * 48672 + (241488 - √(43 : ℝ) * 43 * 216)),
     Real.sq_sqrt (by nlinarith : (0 : ℝ) ≤ 43), Real.sq_sqrt (by nlinarith : (0 : ℝ) ≤ 140608 - √(43 : ℝ) * 48672 + (241488 - √43 * 43 * 216)), mul_nonneg (Real.sqrt_nonneg 43) (Real.sqrt_nonneg (140608 - √43 * 48672 + (241488 - √43 * 43 * 216)))]