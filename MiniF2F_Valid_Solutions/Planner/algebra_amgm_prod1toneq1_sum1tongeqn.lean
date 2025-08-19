import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem algebra_amgm_prod1toneq1_sum1tongeqn (a : ℕ → NNReal) (n : ℕ)
  (h₀ : Finset.prod (Finset.range n) a = 1) : Finset.sum (Finset.range n) a ≥ n := by

  have h_prod_pos : 0 < Finset.prod (Finset.range n) a := by
    all_goals aesop

  have h_ai_ne_zero : ∀ i ∈ Finset.range n, a i ≠ 0 := by
    replace h₀ : (Finset.range n).prod a ≠ 0 := by aesop
    rw [Finset.prod_ne_zero_iff] at h₀
    all_goals simp_all

  have h_ai_pos : ∀ i ∈ Finset.range n, 0 < a i := by
    intros i hi
    simp_all only [ne_eq, gt_iff_lt, Finset.mem_range, tsub_pos_iff_lt, tsub_zero]
    have h_i_mem : i ∈ Finset.range n := Finset.mem_range.mpr hi
    by_contra _
    any_goals simp_all

  have h_ai_real_pos : ∀ i ∈ Finset.range n, 0 < (a i : ℝ) := by
    exact fun i hi ↦ NNReal.coe_pos.2 (h_ai_pos i hi)

  have h_prod_coe : (∏ i in Finset.range n, (a i : ℝ)) = ↑(Finset.prod (Finset.range n) a) := by
    norm_cast

  have h_prod_real_eq_one : (∏ i in Finset.range n, (a i : ℝ)) = 1 := by
    rw [h_prod_coe, h₀, NNReal.coe_one]

  have h_log_prod : Real.log (∏ i in Finset.range n, (a i : ℝ)) = Real.log (1 : ℝ) := by
    rw [h_prod_real_eq_one]

  have h_log_one_is_zero : Real.log (1 : ℝ) = 0 := by
    simp [Real.log_one]

  have h_log_prod_eq_log_one : Real.log (∏ i in Finset.range n, (a i : ℝ)) = 0 := by
    rw[h_log_prod, h_log_one_is_zero]

  have h_log_prod_eq_sum_log : Real.log (∏ i in Finset.range n, (a i : ℝ)) = ∑ i in Finset.range n, Real.log (a i : ℝ) := by
    apply Real.log_prod
    aesop?

  have h_sum_of_logs_is_zero : (∑ i in Finset.range n, Real.log (a i : ℝ)) = 0 := by
    rw [h_log_prod_eq_sum_log] at h_log_prod_eq_log_one
    assumption

  have h_log_le_sub_one : ∀ x : ℝ, 0 < x → Real.log x ≤ x - 1 := by
    exact fun x hx ↦ Real.log_le_sub_one_of_pos hx

  have h_log_le_ai_minus_one : ∀ i ∈ Finset.range n, Real.log (a i : ℝ) ≤ (a i : ℝ) - 1 := by
    exact fun i hi_ind ↦ h_log_le_sub_one (↑(a i)) (h_ai_real_pos i hi_ind)

  have h_sum_log_le_sum_sub_one : (∑ i in Finset.range n, Real.log (a i : ℝ)) ≤ ∑ i in Finset.range n, ((a i : ℝ) - 1) := by
    apply Finset.sum_le_sum h_log_le_ai_minus_one

  have h_zero_le_sum_sub_one : 0 ≤ ∑ i in Finset.range n, ((a i : ℝ) - 1) := by
    linarith only [h_sum_of_logs_is_zero,h_sum_log_le_sum_sub_one]

  have h_sum_sub_distrib : (∑ i in Finset.range n, ((a i : ℝ) - 1)) = (∑ i in Finset.range n, (a i : ℝ)) - (∑ i in Finset.range n, 1) := by
    rw [← Finset.sum_sub_distrib]

  have h_sum_const_one : (∑ i in Finset.range n, (1 : ℝ)) = (Finset.range n).card := by
    rw [Finset.sum_const]
    simp [NNReal]

  have h_card_range_n : (Finset.range n).card = n := by
    simp

  have h_sum_one_is_n : (∑ i in Finset.range n, (1 : ℝ)) = (n : ℝ) := by
    rw [h_sum_const_one, h_card_range_n]

  have h_sum_sub_one_eq_sum_minus_n : (∑ i in Finset.range n, ((a i : ℝ) - 1)) = (∑ i in Finset.range n, (a i : ℝ)) - (n : ℝ) := by
    rw [h_sum_sub_distrib, h_sum_one_is_n]

  have h_zero_le_sum_real_minus_n : 0 ≤ (∑ i in Finset.range n, (a i : ℝ)) - (n : ℝ) := by
    rw [← h_sum_sub_one_eq_sum_minus_n]
    exact h_zero_le_sum_sub_one

  have h_n_le_sum_real : (n : ℝ) ≤ ∑ i in Finset.range n, (a i : ℝ) := by
    linarith

  have h_sum_coe_commute : (∑ i in Finset.range n, (a i : ℝ)) = ↑(Finset.sum (Finset.range n) a) := by
    symm
    norm_cast

  have h_n_le_sum_coe : (n : ℝ) ≤ ↑(Finset.sum (Finset.range n) a) := by
    rwa [h_sum_coe_commute] at h_n_le_sum_real

  have h_n_nnreal_le_sum : (n : NNReal) ≤ Finset.sum (Finset.range n) a := by
    exact_mod_cast h_n_le_sum_coe

  exact h_n_nnreal_le_sum
