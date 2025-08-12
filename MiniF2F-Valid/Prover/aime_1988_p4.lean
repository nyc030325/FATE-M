import Mathlib
open BigOperators Real Nat Topology

theorem aime_1988_p4 (n : ℕ) (a : ℕ → ℝ) (h₀ : ∀ n, abs (a n) < 1)
  (h₁ : (∑ k in Finset.range n, abs (a k)) = 19 + abs (∑ k in Finset.range n, a k)) : 20 ≤ n := by

  have obs₁ := h₀ 0
  simp [abs_lt] at *
  have aux  : ∑ k ∈ Finset.range n, |a k| < ∑ k ∈ Finset.range n, 1
  apply Finset.sum_lt_sum _
  exists 0  <;> aesop
  any_goals
    have := h₁
    simp_all [abs_lt, Finset.sum_const]
  obtain h | h := n.eq_zero_or_pos
  cases h <;> aesop
  all_goals norm_num[abs_eq_max_neg] at *
  first |linarith|aesop
  any_goals simp_all [max_def, Finset.sum_ite]
  all_goals
    aesop
  repeat
    have := h₀ i
    linarith [this]
  all_goals contrapose  this; norm_cast
  all_goals aesop (add simp [Finset.range_succ])
  repeat'
    interval_cases n<;>
    norm_num at *
    <;> linarith [h₀ n]