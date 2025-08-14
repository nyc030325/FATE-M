import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem amc12a_2010_p22 (x : ℝ) : 49 ≤ ∑ k:ℤ in Finset.Icc 1 119, abs (↑k * x - 1) := by

  have h_c_le_one : ∀ k, (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) ≤ 1 := by
    intro y <;> split <;> intros <;> linarith

  have h_c_ge_neg_one : ∀ k, (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) ≥ -1 := by
    case _ => intro k; split_ifs <;> norm_cast

  have h_pointwise_ineq : ∀ k ∈ (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * (↑k * x - 1) ≤ |↑k * x - 1| := by
    any_goals aesop (add simp [abs_eq_max_neg])

  have h_sum_ineq : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * (↑k * x - 1)) ≤ ∑ k in (Finset.Icc 1 119 : Finset ℕ), |↑k * x - 1| := by
    simpa [Finset.Icc] using Finset.sum_le_sum h_pointwise_ineq

  have h_lhs_expand : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * (↑k * x - 1)) = (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * ↑k * x) - (∑ k in (Finset.Icc 1 119 : Finset ℕ), if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) := by
    simp (config := {decide := true}) [Finset.Icc, mul_sub]

  have h_lhs_factor_x : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * ↑k * x) = (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * ↑k) * x := by
    rw [Finset.sum_mul]

  have h_lhs_rewritten : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * (↑k * x - 1)) = (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * ↑k) * x - (∑ k in (Finset.Icc 1 119 : Finset ℕ), if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) := by
    rw [h_lhs_expand, h_lhs_factor_x]

  have h_sum_weighted_k_split : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * ↑k) = (∑ k in (Finset.Icc 1 84 : Finset ℕ), (-1:ℝ) * ↑k) + (∑ k in (Finset.Icc 85 119 : Finset ℕ), (1:ℝ) * ↑k) := by
    convert rfl <;> norm_cast <;> simp[Finset.sum_const] <;> norm_cast

  have h_sum_1_to_84 : (∑ k in (Finset.Icc 1 84 : Finset ℕ), (k:ℝ)) = (3570 : ℝ) := by
    on_goal -1 => erw [Finset.sum_Icc_succ_top]
    rw [Finset.sum_eq_multiset_sum] <;> norm_cast
    norm_cast <;> norm_num [Finset.sum_Icc_succ_top] <;>
      push_cast <;>
    linarith
    norm_num

  have h_sum_weighted_k_part1 : (∑ k in (Finset.Icc 1 84 : Finset ℕ), (-1:ℝ) * ↑k) = -(3570 : ℝ) := by
    simp [← Finset.mul_sum, h_sum_1_to_84]

  have h_sum_1_to_119 : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (k:ℝ)) = (7140 : ℝ) := by
    norm_num[Finset.sum_Icc_succ_top]

  have h_sum_85_to_119_decomp : (∑ k in (Finset.Icc 85 119 : Finset ℕ), (k:ℝ)) = (∑ k in (Finset.Icc 1 119 : Finset ℕ), (k:ℝ)) - (∑ k in (Finset.Icc 1 84 : Finset ℕ), (k:ℝ)) := by
    set_option simprocs false in simp [Finset.sum_Icc_succ_top]
    norm_num  <;>
    abel1

  have h_sum_85_to_119_val : (∑ k in (Finset.Icc 85 119 : Finset ℕ), (k:ℝ)) = (7140 : ℝ) - (3570 : ℝ) := by
    rw [h_sum_85_to_119_decomp, h_sum_1_to_119, h_sum_1_to_84]

  have h_sum_85_to_119_final : (∑ k in (Finset.Icc 85 119 : Finset ℕ), (k:ℝ)) = (3570 : ℝ) := by
    norm_num [h_sum_85_to_119_val]

  have h_sum_weighted_k_part2 : (∑ k in (Finset.Icc 85 119 : Finset ℕ), (1:ℝ) * ↑k) = (3570 : ℝ) := by
    simp [h_sum_85_to_119_final]

  have h_sum_weighted_k_is_zero : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * ↑k) = (0 : ℝ) := by
    rw [h_sum_weighted_k_split, h_sum_weighted_k_part1, h_sum_weighted_k_part2]
    norm_num

  have h_sum_c_split : (∑ k in (Finset.Icc 1 119 : Finset ℕ), if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) = (∑ k in (Finset.Icc 1 84 : Finset ℕ), (-1:ℝ)) + (∑ k in (Finset.Icc 85 119 : Finset ℕ), (1:ℝ)) := by
    repeat rw [Finset.sum_ite] <;> try (solve_by_elim) <;> norm_num

  have h_card_1_to_84 : (Finset.Icc 1 84 : Finset ℕ).card = 84 := by
    exact rfl

  have h_sum_c_part1 : (∑ k in (Finset.Icc 1 84 : Finset ℕ), (-1:ℝ)) = -(84 : ℝ) := by
    rw [Finset.sum_const] <;> simp [h_card_1_to_84]

  have h_card_85_to_119 : (Finset.Icc 85 119 : Finset ℕ).card = 35 := by
    exact rfl

  have h_sum_c_part2 : (∑ k in (Finset.Icc 85 119 : Finset ℕ), (1:ℝ)) = (35 : ℝ) := by
    rw [Finset.sum_const] <;>norm_num [h_card_85_to_119]

  have h_sum_c_is_neg_49 : (∑ k in (Finset.Icc 1 119 : Finset ℕ), if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) = -(49 : ℝ) := by
    rw [h_sum_c_split, h_sum_c_part1, h_sum_c_part2] <;>
    linarith

  have h_lhs_value : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * (↑k * x - 1)) = (0 : ℝ) * x - (-(49 : ℝ)) := by
    rw [h_lhs_rewritten, h_sum_weighted_k_is_zero, h_sum_c_is_neg_49]

  have h_lhs_final_value : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * (↑k * x - 1)) = (49 : ℝ) := by
    simpa using h_lhs_value

  simpa only [h_lhs_final_value] using h_sum_ineq
