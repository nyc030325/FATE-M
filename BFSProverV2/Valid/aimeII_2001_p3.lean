import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem aimeII_2001_p3 (x : ℕ → ℤ) (h₀ : x 1 = 211) (h₂ : x 2 = 375) (h₃ : x 3 = 420)
  (h₄ : x 4 = 523) (h₆ : ∀ n ≥ 5, x n = x (n - 1) - x (n - 2) + x (n - 3) - x (n - 4)) :
  x 531 + x 753 + x 975 = 898 := by

  have h_x5_def : x 5 = x 4 - x 3 + x 2 - x 1
  simp [h₆, Nat.sub_add_cancel]

  have h_x5_val : x 5 = (523 : ℤ) - 420 + 375 - 211
  simp [h_x5_def, h₄, h₃, h₂, h₀]

  have h_x5 : x 5 = 267
  linarith![h_x5_def, h_x5_val, h₀, h₂, h₃, h₄, h₆]

  have h_x6_def : x 6 = x 5 - x 4 + x 3 - x 2
  focus all_goals simp [h₆, h_x5, h₃, h₂, h₀]

  have h_x6_val : x 6 = (267 : ℤ) - 523 + 420 - 375
  simp_all <;> abel

  have h_x6 : x 6 = -211
  repeat' assumption

  have h_x6_eq_neg_x1 : x 6 = -x 1
  repeat' simp [*, h₆]

  have h_x7_def : x 7 = x 6 - x 5 + x 4 - x 3
  repeat' simp [*, h₆]

  have h_x7_val : x 7 = (-211 : ℤ) - 267 + 523 - 420
  linarith! [h₀, h₂, h₃, h₄, h_x5, h_x6]

  have h_x7 : x 7 = -375
  simp [h_x7_val] <;> omega

  have h_x7_eq_neg_x2 : x 7 = -x 2
  simpa [h_x7 , h₂] using Eq.symm <| by linarith

  have h_rec_n_minus_1 : ∀ n, 6 ≤ n → x (n - 1) = x (n - 2) - x (n - 3) + x (n - 4) - x (n - 5)
  intro n hyp_6_le_n
  induction n <;> try simp_all

  have h_sum_recs : ∀ n, 6 ≤ n → x n + x (n - 1) = (x (n - 1) - x (n - 2) + x (n - 3) - x (n - 4)) + (x (n - 2) - x (n - 3) + x (n - 4) - x (n - 5))
  intros n hn_test <;> linarith [h₆ n (by omega), h_rec_n_minus_1 n (by omega)]

  have h_sum_recs_cancel : ∀ n, 6 ≤ n → x n + x (n - 1) = x (n - 1) - x (n - 5)
  exact fun n new_ineq => by linarith [h_sum_recs n new_ineq]

  have h_simple_rec : ∀ n, 6 ≤ n → x n = -x (n - 5)
  intro n h_comb
  linarith [h_sum_recs_cancel n h_comb]

  have h_period_5_neg : ∀ k, 1 ≤ k → x (k + 5) = -x k
  intro n _
  exact h_simple_rec (n + 5) <| by omega

  have h_period_10 : ∀ k, 1 ≤ k → x (k + 10) = x k
  simp [Nat.add_assoc, h_period_5_neg]
  exact
    fun startpoint period => by linarith [h_period_5_neg startpoint period]

  have h_period_10_mul : ∀ (k m : ℕ), 1 ≤ k → x (k + m * 10) = x k
  intro k m h_le1
  induction' m with d hd
  any_goals simp  at *
  have plus_10 := h_period_10 (k + d * 10) <| by omega
  rw [add_mul]
  simp[← add_assoc, hd, plus_10]

  have h_531_decomp : (531 : ℕ) = 1 + 53 * 10
  simp [Int.add_emod, Int.mul_emod, Int.emod_emod_of_dvd]

  have hx531 : x 531 = x 1
  nth_rw 1 [h_531_decomp]
  convert h_period_10_mul 1 53 _ using 1 <;> linarith

  have h_753_decomp : (753 : ℕ) = 3 + 75 * 10
  repeat' linarith!

  have hx753 : x 753 = x 3
  try rw [h_753_decomp]; apply h_period_10_mul <;> simp

  have h_975_decomp : (975 : ℕ) = 5 + 97 * 10
  norm_num                <;> omega

  have hx975 : x 975 = x 5
  convert h_period_10_mul 5 97 (by decide) using 2

  have h_target_sum_rewritten : x 531 + x 753 + x 975 = x 1 + x 3 + x 5
  iterate rw [hx531, hx753, hx975] <;> ring

  have h_subst_final_vals : x 1 + x 3 + x 5 = (211 : ℤ) + 420 + 267
  simp [h₀,h₃,h_x5]

  have h_final_calc : (211 : ℤ) + 420 + 267 = 898
  decide      <;> omega

  linarith[h_target_sum_rewritten,h_subst_final_vals,h_final_calc]
