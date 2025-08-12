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

theorem aime_1997_p11 (x : ℝ)
(h₀ :
x =
(∑ n in Finset.Icc (1 : ℕ) 44, Real.cos (n * Real.pi / 180)) /
∑ n in Finset.Icc (1 : ℕ) 44, Real.sin (n * Real.pi / 180)) :
Int.floor (100 * x) = 241  := by'

  suffices h_sin_terms_positive : ∀ n ∈ (Finset.Icc (1 : ℕ) 44 : Finset ℕ), 0 < Real.sin ((n : ℝ) * Real.pi / 180)
  suffices h_denominator_positive : 0 < ∑ n in (Finset.Icc (1 : ℕ) 44 : Finset ℕ), Real.sin (n * Real.pi / 180)
  suffices h_cos_denom_ne_zero : Real.sin ((Real.pi / 180) / 2) ≠ 0
  suffices h_cos_product_to_sum_identity : ∀ n : ℕ, 2 * Real.cos (n * (Real.pi / 180)) * Real.sin ((Real.pi / 180) / 2) = Real.sin ((n + 1/2) * (Real.pi / 180)) - Real.sin ((n - 1/2) * (Real.pi / 180))
  suffices h_cos_telescoping_sum : ∑ n in (Finset.Icc (1 : ℕ) 44 : Finset ℕ), (Real.sin ((n + 1/2) * (Real.pi / 180)) - Real.sin ((n - 1/2) * (Real.pi / 180))) = Real.sin ((44 + 1/2) * (Real.pi / 180)) - Real.sin ((1 - 1/2) * (Real.pi / 180))
  suffices h_cos_sum_times_sin : (∑ n in (Finset.Icc (1 : ℕ) 44 : Finset ℕ), Real.cos (n * (Real.pi / 180))) * (2 * Real.sin ((Real.pi / 180) / 2)) = Real.sin (44.5 * (Real.pi / 180)) - Real.sin (0.5 * (Real.pi / 180))
  suffices h_cos_rhs_sum_to_product : Real.sin (44.5 * (Real.pi / 180)) - Real.sin (0.5 * (Real.pi / 180)) = 2 * Real.sin (44 * (Real.pi / 180) / 2) * Real.cos (((44 : ℝ) + 1) * (Real.pi / 180) / 2)
  suffices h_sum_cos : ∑ n in (Finset.Icc (1 : ℕ) 44 : Finset ℕ), Real.cos (n * (Real.pi / 180)) = Real.sin (44 * (Real.pi / 180) / 2) * Real.cos (((44 : ℝ) + 1) * (Real.pi / 180) / 2) / Real.sin ((Real.pi / 180) / 2)
  suffices h_sin_product_to_sum_identity : ∀ n : ℕ, 2 * Real.sin (n * (Real.pi / 180)) * Real.sin ((Real.pi / 180) / 2) = Real.cos ((n - 1/2) * (Real.pi / 180)) - Real.cos ((n + 1/2) * (Real.pi / 180))
  suffices h_sin_telescoping_sum : ∑ n in (Finset.Icc (1 : ℕ) 44 : Finset ℕ), (Real.cos ((n - 1/2) * (Real.pi / 180)) - Real.cos ((n + 1/2) * (Real.pi / 180))) = Real.cos ((1 - 1/2) * (Real.pi / 180)) - Real.cos ((44 + 1/2) * (Real.pi / 180))
  suffices h_sin_sum_times_sin : (∑ n in (Finset.Icc (1 : ℕ) 44 : Finset ℕ), Real.sin (n * (Real.pi / 180))) * (2 * Real.sin ((Real.pi / 180) / 2)) = Real.cos (0.5 * (Real.pi / 180)) - Real.cos (44.5 * (Real.pi / 180))
  suffices h_sin_rhs_sum_to_product : Real.cos (0.5 * (Real.pi / 180)) - Real.cos (44.5 * (Real.pi / 180)) = 2 * Real.sin (44 * (Real.pi / 180) / 2) * Real.sin (((44 : ℝ) + 1) * (Real.pi / 180) / 2)
  suffices h_sum_sin : ∑ n in (Finset.Icc (1 : ℕ) 44 : Finset ℕ), Real.sin (n * (Real.pi / 180)) = Real.sin (44 * (Real.pi / 180) / 2) * Real.sin (((44 : ℝ) + 1) * (Real.pi / 180) / 2) / Real.sin ((Real.pi / 180) / 2)
  suffices h_sum_cos_eval : ∑ n in (Finset.Icc (1 : ℕ) 44 : Finset ℕ), Real.cos (n * Real.pi / 180) = Real.sin (11 * Real.pi / 90) * Real.cos (Real.pi / 8) / Real.sin (Real.pi / 360)
  suffices h_sum_sin_eval : ∑ n in (Finset.Icc (1 : ℕ) 44 : Finset ℕ), Real.sin (n * Real.pi / 180) = Real.sin (11 * Real.pi / 90) * Real.sin (Real.pi / 8) / Real.sin (Real.pi / 360)
  suffices h_sin_factor1_ne_zero : Real.sin (11 * Real.pi / 90) ≠ 0
  suffices h_sin_factor2_ne_zero : Real.sin (Real.pi / 360) ≠ 0
  suffices hx_is_cot_ratio : x = Real.cos (Real.pi / 8) / Real.sin (Real.pi / 8)
  suffices hx_is_cot : x = Real.cot (Real.pi / 8)
  suffices h_cot_half_angle : Real.cot (Real.pi / 8) = (1 + Real.cos (Real.pi / 4)) / Real.sin (Real.pi / 4)
  suffices hx_value : x = Real.sqrt 2 + 1
  suffices h_100x_value : 100 * x = 100 * Real.sqrt 2 + 100
  suffices h_sqrt2_lower_bound : (1.414 : ℝ) < Real.sqrt 2
  suffices h_sqrt2_upper_bound : Real.sqrt 2 < (1.415 : ℝ)
  suffices h_100x_lower_bound : 100 * (1.414 : ℝ) + 100 < 100 * x
  suffices h_100x_upper_bound : 100 * x < 100 * (1.415 : ℝ) + 100
  suffices h_floor_ge : (241 : ℤ) ≤ Int.floor (100 * x)
  suffices h_floor_le : Int.floor (100 * x) ≤ (241 : ℤ)

  apply Int.le_antisymm <;> simp [h_floor_le,  h_floor_ge]
  norm_num at h_100x_lower_bound h_100x_upper_bound
  rw [Int.floor_eq_iff.mpr]
  split_ands <;> norm_num1 at * <;>
  linarith [(show (√2 : ℝ) < 483 / 2 / 100 by norm_num1; linarith [h_sqrt2_upper_bound])]
  norm_num [Int.le_floor, Int.lt_iff_add_one_le] at * <;> nlinarith [h_100x_lower_bound, h_100x_upper_bound]
  norm_num1 at * <;> nlinarith[Real.sqrt_nonneg (2 : ℝ)]
  calc
    100 * 1.414 + 100 < 100 * √2 + 100 := by simp [h_sqrt2_lower_bound]
    _ = 100 * x := by rw[← h_100x_value ]
  norm_num [Real.sqrt_lt]
  refine lt_sqrt_of_sq_lt (by norm_num)
  rw[hx_value,mul_add] <;>linear_combination 100 * √2 + 100
  rw [hx_is_cot, h_cot_half_angle, cos_pi_div_four, sin_pi_div_four]
  rw [div_eq_iff] <;> ring_nf <;> field_simp <;> linarith
  repeat' rw [Real.cot_eq_cos_div_sin]
  rw [show (Real.pi / 4 : ℝ) = 2 * (Real.pi / 8 : ℝ) by ring,
    cos_two_mul, sin_two_mul]
  rw [add_comm, ← sub_eq_zero]
  have hπ8 : Real.pi / 8 = Real.pi / 4 / 2 := by ring
  by_cases h_sin : sin (Real.pi / 8) = 0 <;> by_cases h_cos : cos (Real.pi / 8) = 0 <;>
  field_simp [h_sin, h_cos] <;> try ring
  rcases eq_or_ne (√(2 - √2)) 0 with h | h <;> rcases eq_or_ne (√(2 + √2)) 0 with h' | h' <;>
  field_simp [h, h'] <;>
  ring
  field_simp [pow_three] <;>ring_nf
  rw[hx_is_cot_ratio, Real.cot_eq_cos_div_sin] <;> ring
  field_simp [h₀, h_sum_cos_eval, h_sum_sin_eval, mul_div_mul_left]
  exact sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])   (by linarith [Real.pi_pos])   |>.ne'
  refine (sin_pos_of_pos_of_lt_pi ?_ ?_).ne' <;> linarith [pi_pos, h_denominator_positive]
  norm_num at h_sum_sin ⊢
  all_goals ring_nf at *; field_simp [h_cos_denom_ne_zero]
  all_goals field_simp [mul_assoc, mul_comm, mul_left_comm] at * <;> try linarith
  ring_nf at * <;>
  all_goals ring
  convert h_sum_cos using 3
  ring_nf
  <;> simp
  rw [eq_div_iff] <;> try nlinarith [@Real.sin_pi_div_two]
  first | apply @sin_pos_of_pos_of_lt_pi _ _ | positivity
  rw [ cos_sub_cos] <;>ring
  all_goals norm_num [neg_mul]
  norm_num at h_sin_telescoping_sum
  simp only [← Finset.sum_sub_distrib] at h_sin_telescoping_sum
  norm_num only [sub_eq_neg_add, add_assoc, add_comm, add_left_comm] at * <;> simp_all
  rw [← h_sin_telescoping_sum]
  simp only [Finset.sum_mul, h_sin_product_to_sum_identity]
  apply Finset.sum_congr rfl
  intro n _
  linarith [@h_sin_product_to_sum_identity n]
  norm_num [Finset.sum_Icc_succ_top, add_sub_assoc] <;> abel
  intros n <;> simp [← sub_eq_zero, cos_sub_cos]
  ring_nf <;> field_simp <;>
  simp_all [cos_add, cos_sub, sin_add, sin_sub]
  any_goals simp [ neg_div]
  rw [h_cos_rhs_sum_to_product] at h_cos_sum_times_sin
  all_goals field_simp at * <;> nlinarith [@Real.sin_pos_of_pos_of_lt_pi (44 * Real.pi / 180) _ _]
  classical
    field_simp [two_mul, h_cos_denom_ne_zero] at *
    nlinarith [h_denominator_positive]
  try rw [Real.sin_sub_sin]
  congr<;> ring
  simp_all [← Finset.sum_mul, mul_assoc] <;> norm_num
  field_simp [h_sin_terms_positive] at h_cos_product_to_sum_identity h_cos_telescoping_sum ⊢
  simp [ Finset.sum_mul, h_cos_telescoping_sum]
  set s : Finset ℕ := Finset.Icc 1 44
  set s' := Finset.Icc 1 44
  simp_all [mul_div_assoc]
  nth_rewrite 1 [← mul_one (2 : ℝ)] at h_cos_telescoping_sum
  simp_all [← mul_assoc, mul_right_comm]
  norm_num at h₀ h_denominator_positive h_cos_telescoping_sum ⊢
  convert h_cos_telescoping_sum using 2 <;>simp [Finset.sum_mul, mul_comm, mul_assoc, mul_left_comm]
  rw [← Finset.sum_sub_distrib]
  congr with n
  specialize h_cos_denom_ne_zero
  ring_nf at * <;> try simp [h_cos_product_to_sum_identity]
  try rw [sin_sub_sin]
  ring
  all_goals norm_num [Finset.Icc, h₀] at *
  norm_num [LocallyFiniteOrder.finsetIcc]
  norm_num[←sub_eq_zero]
  all_goals norm_num [List.range', List.map]
  all_goals ring
                <;> simp [← sub_eq_zero]
  intros n <;> field_simp [sin_sub_sin] <;> ring
  exact ne_of_gt (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  try apply Finset.sum_pos <;> aesop
  refine' fun n h_n => sin_pos_of_mem_Ioo ⟨_, _⟩ <;> norm_num
  obtain hn | hn :=  Finset.mem_Icc.mp  h_n
  any_goals
    simp [Real.pi_pos]
  all_goals
      positivity
  simp [Finset.mem_Icc] at *
  rcases h_n with ⟨h_le , h_le'⟩
  all_goals rw [div_lt_iff (by positivity), mul_comm] <;> norm_num [Real.pi_pos] <;>
          linarith [h_le, h_le']
