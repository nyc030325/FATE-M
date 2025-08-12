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

theorem algebra_amgm_prod1toneq1_sum1tongeqn (a : ℕ → NNReal) (n : ℕ)
  (h₀ : Finset.prod (Finset.range n) a = 1) : Finset.sum (Finset.range n) a ≥ n := by'

  suffices h_prod_pos : 0 < Finset.prod (Finset.range n) a
  suffices h_ai_ne_zero : ∀ i ∈ Finset.range n, a i ≠ 0
  suffices h_ai_pos : ∀ i ∈ Finset.range n, 0 < a i
  suffices h_ai_real_pos : ∀ i ∈ Finset.range n, 0 < (a i : ℝ)
  suffices h_prod_coe : (∏ i in Finset.range n, (a i : ℝ)) = ↑(Finset.prod (Finset.range n) a)
  suffices h_prod_real_eq_one : (∏ i in Finset.range n, (a i : ℝ)) = 1
  suffices h_log_prod : Real.log (∏ i in Finset.range n, (a i : ℝ)) = Real.log (1 : ℝ)
  suffices h_log_one_is_zero : Real.log (1 : ℝ) = 0
  suffices h_log_prod_eq_log_one : Real.log (∏ i in Finset.range n, (a i : ℝ)) = 0
  suffices h_log_prod_eq_sum_log : Real.log (∏ i in Finset.range n, (a i : ℝ)) = ∑ i in Finset.range n, Real.log (a i : ℝ)
  suffices h_sum_of_logs_is_zero : (∑ i in Finset.range n, Real.log (a i : ℝ)) = 0
  suffices h_log_le_sub_one : ∀ x : ℝ, 0 < x → Real.log x ≤ x - 1
  suffices h_log_le_ai_minus_one : ∀ i ∈ Finset.range n, Real.log (a i : ℝ) ≤ (a i : ℝ) - 1
  suffices h_sum_log_le_sum_sub_one : (∑ i in Finset.range n, Real.log (a i : ℝ)) ≤ ∑ i in Finset.range n, ((a i : ℝ) - 1)
  suffices h_zero_le_sum_sub_one : 0 ≤ ∑ i in Finset.range n, ((a i : ℝ) - 1)
  suffices h_sum_sub_distrib : (∑ i in Finset.range n, ((a i : ℝ) - 1)) = (∑ i in Finset.range n, (a i : ℝ)) - (∑ i in Finset.range n, 1)
  suffices h_sum_const_one : (∑ i in Finset.range n, (1 : ℝ)) = (Finset.range n).card
  suffices h_card_range_n : (Finset.range n).card = n
  suffices h_sum_one_is_n : (∑ i in Finset.range n, (1 : ℝ)) = (n : ℝ)
  suffices h_sum_sub_one_eq_sum_minus_n : (∑ i in Finset.range n, ((a i : ℝ) - 1)) = (∑ i in Finset.range n, (a i : ℝ)) - (n : ℝ)
  suffices h_zero_le_sum_real_minus_n : 0 ≤ (∑ i in Finset.range n, (a i : ℝ)) - (n : ℝ)
  suffices h_n_le_sum_real : (n : ℝ) ≤ ∑ i in Finset.range n, (a i : ℝ)
  suffices h_sum_coe_commute : (∑ i in Finset.range n, (a i : ℝ)) = ↑(Finset.sum (Finset.range n) a)
  suffices h_n_le_sum_coe : (n : ℝ) ≤ ↑(Finset.sum (Finset.range n) a)
  suffices h_n_nnreal_le_sum : (n : NNReal) ≤ Finset.sum (Finset.range n) a

  exact h_n_nnreal_le_sum
  exact_mod_cast h_n_le_sum_coe
  rwa [h_sum_coe_commute] at h_n_le_sum_real
  symm
  norm_cast
  linarith
  rw [← h_sum_sub_one_eq_sum_minus_n]
  exact h_zero_le_sum_sub_one
  rw [h_sum_sub_distrib, h_sum_one_is_n]
  rw [h_sum_const_one, h_card_range_n]
  simp
  rw [Finset.sum_const]
  simp [NNReal]
  rw [← Finset.sum_sub_distrib]
  linarith only [h_sum_of_logs_is_zero,h_sum_log_le_sum_sub_one]
  apply Finset.sum_le_sum h_log_le_ai_minus_one
  exact fun i hi_ind ↦ h_log_le_sub_one (↑(a i)) (h_ai_real_pos i hi_ind)
  exact fun x hx ↦ Real.log_le_sub_one_of_pos hx
  rw [h_log_prod_eq_sum_log] at h_log_prod_eq_log_one
  assumption
  apply Real.log_prod
  aesop?
  rw[h_log_prod, h_log_one_is_zero]
  simp [Real.log_one]
  rw [h_prod_real_eq_one]
  rw [h_prod_coe, h₀, NNReal.coe_one]
  norm_cast
  exact fun i hi ↦ NNReal.coe_pos.2 (h_ai_pos i hi)
  intros i hi
  simp_all only [ne_eq, gt_iff_lt, Finset.mem_range, tsub_pos_iff_lt, tsub_zero]
  have h_i_mem : i ∈ Finset.range n := Finset.mem_range.mpr hi
  by_contra _
  any_goals simp_all
  replace h₀ : (Finset.range n).prod a ≠ 0 := by aesop
  rw [Finset.prod_ne_zero_iff] at h₀
  all_goals simp_all
  all_goals aesop
