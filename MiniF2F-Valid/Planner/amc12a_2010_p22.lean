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


theorem amc12a_2010_p22 (x : ℝ) : 49 ≤ ∑ k:ℤ in Finset.Icc 1 119, abs (↑k * x - 1) := by'

  suffices h_c_le_one : ∀ k, (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) ≤ 1
  suffices h_c_ge_neg_one : ∀ k, (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) ≥ -1
  suffices h_pointwise_ineq : ∀ k ∈ (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * (↑k * x - 1) ≤ |↑k * x - 1|
  suffices h_sum_ineq : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * (↑k * x - 1)) ≤ ∑ k in (Finset.Icc 1 119 : Finset ℕ), |↑k * x - 1|
  suffices h_lhs_expand : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * (↑k * x - 1)) = (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * ↑k * x) - (∑ k in (Finset.Icc 1 119 : Finset ℕ), if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ))
  suffices h_lhs_factor_x : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * ↑k * x) = (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * ↑k) * x
  suffices h_lhs_rewritten : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * (↑k * x - 1)) = (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * ↑k) * x - (∑ k in (Finset.Icc 1 119 : Finset ℕ), if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ))
  suffices h_sum_weighted_k_split : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * ↑k) = (∑ k in (Finset.Icc 1 84 : Finset ℕ), (-1:ℝ) * ↑k) + (∑ k in (Finset.Icc 85 119 : Finset ℕ), (1:ℝ) * ↑k)
  suffices h_sum_1_to_84 : (∑ k in (Finset.Icc 1 84 : Finset ℕ), (k:ℝ)) = (3570 : ℝ)
  suffices h_sum_weighted_k_part1 : (∑ k in (Finset.Icc 1 84 : Finset ℕ), (-1:ℝ) * ↑k) = -(3570 : ℝ)
  suffices h_sum_1_to_119 : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (k:ℝ)) = (7140 : ℝ)
  suffices h_sum_85_to_119_decomp : (∑ k in (Finset.Icc 85 119 : Finset ℕ), (k:ℝ)) = (∑ k in (Finset.Icc 1 119 : Finset ℕ), (k:ℝ)) - (∑ k in (Finset.Icc 1 84 : Finset ℕ), (k:ℝ))
  suffices h_sum_85_to_119_val : (∑ k in (Finset.Icc 85 119 : Finset ℕ), (k:ℝ)) = (7140 : ℝ) - (3570 : ℝ)
  suffices h_sum_85_to_119_final : (∑ k in (Finset.Icc 85 119 : Finset ℕ), (k:ℝ)) = (3570 : ℝ)
  suffices h_sum_weighted_k_part2 : (∑ k in (Finset.Icc 85 119 : Finset ℕ), (1:ℝ) * ↑k) = (3570 : ℝ)
  suffices h_sum_weighted_k_is_zero : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * ↑k) = (0 : ℝ)
  suffices h_sum_c_split : (∑ k in (Finset.Icc 1 119 : Finset ℕ), if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) = (∑ k in (Finset.Icc 1 84 : Finset ℕ), (-1:ℝ)) + (∑ k in (Finset.Icc 85 119 : Finset ℕ), (1:ℝ))
  suffices h_card_1_to_84 : (Finset.Icc 1 84 : Finset ℕ).card = 84
  suffices h_sum_c_part1 : (∑ k in (Finset.Icc 1 84 : Finset ℕ), (-1:ℝ)) = -(84 : ℝ)
  suffices h_card_85_to_119 : (Finset.Icc 85 119 : Finset ℕ).card = 35
  suffices h_sum_c_part2 : (∑ k in (Finset.Icc 85 119 : Finset ℕ), (1:ℝ)) = (35 : ℝ)
  suffices h_sum_c_is_neg_49 : (∑ k in (Finset.Icc 1 119 : Finset ℕ), if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) = -(49 : ℝ)
  suffices h_lhs_value : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * (↑k * x - 1)) = (0 : ℝ) * x - (-(49 : ℝ))
  suffices h_lhs_final_value : (∑ k in (Finset.Icc 1 119 : Finset ℕ), (if 1 ≤ k ∧ k ≤ 84 then (-1:ℝ) else (1:ℝ)) * (↑k * x - 1)) = (49 : ℝ)

  simpa only [h_lhs_final_value] using h_sum_ineq
  simpa using h_lhs_value
  rw [h_lhs_rewritten, h_sum_weighted_k_is_zero, h_sum_c_is_neg_49]
  rw [h_sum_c_split, h_sum_c_part1, h_sum_c_part2] <;>
  linarith
  rw [Finset.sum_const] <;>norm_num [h_card_85_to_119]
  exact rfl
  rw [Finset.sum_const] <;> simp [h_card_1_to_84]
  exact rfl
  repeat rw [Finset.sum_ite] <;> try (solve_by_elim) <;> norm_num
  rw [h_sum_weighted_k_split, h_sum_weighted_k_part1, h_sum_weighted_k_part2]
  norm_num
  simp [h_sum_85_to_119_final]
  norm_num [h_sum_85_to_119_val]
  rw [h_sum_85_to_119_decomp, h_sum_1_to_119, h_sum_1_to_84]
  set_option simprocs false in simp [Finset.sum_Icc_succ_top]
  norm_num  <;>
  abel1
  norm_num[Finset.sum_Icc_succ_top]
  simp [← Finset.mul_sum, h_sum_1_to_84]
  on_goal -1 => erw [Finset.sum_Icc_succ_top]
  rw [Finset.sum_eq_multiset_sum] <;> norm_cast
  norm_cast <;> norm_num [Finset.sum_Icc_succ_top] <;>
    push_cast <;>
  linarith
  norm_num
  convert rfl <;> norm_cast <;> simp[Finset.sum_const] <;> norm_cast
  rw [h_lhs_expand, h_lhs_factor_x]
  rw [Finset.sum_mul]
  simp (config := {decide := true}) [Finset.Icc, mul_sub]
  simpa [Finset.Icc] using Finset.sum_le_sum h_pointwise_ineq
  any_goals aesop (add simp [abs_eq_max_neg])
  case _ => intro k; split_ifs <;> norm_cast
  intro y <;> split <;> intros <;> linarith
