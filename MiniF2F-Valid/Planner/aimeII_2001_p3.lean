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

theorem aimeII_2001_p3 (x : ℕ → ℤ) (h₀ : x 1 = 211) (h₂ : x 2 = 375) (h₃ : x 3 = 420)
  (h₄ : x 4 = 523) (h₆ : ∀ n ≥ 5, x n = x (n - 1) - x (n - 2) + x (n - 3) - x (n - 4)) :
  x 531 + x 753 + x 975 = 898 := by'

  suffices h_x5_def : x 5 = x 4 - x 3 + x 2 - x 1
  suffices h_x5_val : x 5 = (523 : ℤ) - 420 + 375 - 211
  suffices h_x5 : x 5 = 267
  suffices h_x6_def : x 6 = x 5 - x 4 + x 3 - x 2
  suffices h_x6_val : x 6 = (267 : ℤ) - 523 + 420 - 375
  suffices h_x6 : x 6 = -211
  suffices h_x6_eq_neg_x1 : x 6 = -x 1
  suffices h_x7_def : x 7 = x 6 - x 5 + x 4 - x 3
  suffices h_x7_val : x 7 = (-211 : ℤ) - 267 + 523 - 420
  suffices h_x7 : x 7 = -375
  suffices h_x7_eq_neg_x2 : x 7 = -x 2
  suffices h_rec_n_minus_1 : ∀ n, 6 ≤ n → x (n - 1) = x (n - 2) - x (n - 3) + x (n - 4) - x (n - 5)
  suffices h_sum_recs : ∀ n, 6 ≤ n → x n + x (n - 1) = (x (n - 1) - x (n - 2) + x (n - 3) - x (n - 4)) + (x (n - 2) - x (n - 3) + x (n - 4) - x (n - 5))
  suffices h_sum_recs_cancel : ∀ n, 6 ≤ n → x n + x (n - 1) = x (n - 1) - x (n - 5)
  suffices h_simple_rec : ∀ n, 6 ≤ n → x n = -x (n - 5)
  suffices h_period_5_neg : ∀ k, 1 ≤ k → x (k + 5) = -x k
  suffices h_period_10 : ∀ k, 1 ≤ k → x (k + 10) = x k
  suffices h_period_10_mul : ∀ (k m : ℕ), 1 ≤ k → x (k + m * 10) = x k
  suffices h_531_decomp : (531 : ℕ) = 1 + 53 * 10
  suffices hx531 : x 531 = x 1
  suffices h_753_decomp : (753 : ℕ) = 3 + 75 * 10
  suffices hx753 : x 753 = x 3
  suffices h_975_decomp : (975 : ℕ) = 5 + 97 * 10
  suffices hx975 : x 975 = x 5
  suffices h_target_sum_rewritten : x 531 + x 753 + x 975 = x 1 + x 3 + x 5
  suffices h_subst_final_vals : x 1 + x 3 + x 5 = (211 : ℤ) + 420 + 267
  suffices h_final_calc : (211 : ℤ) + 420 + 267 = 898

  linarith[h_target_sum_rewritten,h_subst_final_vals,h_final_calc]
  decide      <;> omega
  simp [h₀,h₃,h_x5]
  iterate rw [hx531, hx753, hx975] <;> ring
  convert h_period_10_mul 5 97 (by decide) using 2
  norm_num                <;> omega
  try rw [h_753_decomp]; apply h_period_10_mul <;> simp
  repeat' linarith!
  nth_rw 1 [h_531_decomp]
  convert h_period_10_mul 1 53 _ using 1 <;> linarith
  simp [Int.add_emod, Int.mul_emod, Int.emod_emod_of_dvd]
  intro k m h_le1
  induction' m with d hd
  any_goals simp  at *
  have plus_10 := h_period_10 (k + d * 10) <| by omega
  rw [add_mul]
  simp[← add_assoc, hd, plus_10]
  simp [Nat.add_assoc, h_period_5_neg]
  exact
    fun startpoint period => by linarith [h_period_5_neg startpoint period]
  intro n _
  exact h_simple_rec (n + 5) <| by omega
  intro n h_comb
  linarith [h_sum_recs_cancel n h_comb]
  exact fun n new_ineq => by linarith [h_sum_recs n new_ineq]
  intros n hn_test <;> linarith [h₆ n (by omega), h_rec_n_minus_1 n (by omega)]
  intro n hyp_6_le_n
  induction n <;> try simp_all
  simpa [h_x7 , h₂] using Eq.symm <| by linarith
  simp [h_x7_val] <;> omega
  linarith! [h₀, h₂, h₃, h₄, h_x5, h_x6]
  repeat' simp [*, h₆]
  simp_all only [Int.sub_neg, Int.neg_neg] <;> ring
  repeat' assumption
  simp_all <;> abel
  all_goals simp [h₆, h_x5, h₃, h₂, h₀]
  linarith![h_x5_def, h_x5_val, h₀, h₂, h₃, h₄, h₆]
  simp [h_x5_def, h₄, h₃, h₂, h₀]
  simp [h₆, Nat.sub_add_cancel]
