import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem aimeII_2020_p6 (t : ℕ → ℚ) (h₀ : t 1 = 20) (h₁ : t 2 = 21)
  (h₂ : ∀ n ≥ 3, t n = (5 * t (n - 1) + 1) / (25 * t (n - 2))) :
  ↑(t 2020).den + (t 2020).num = 626 := by

  have h_t3_div : t 3 = (106 : ℚ) / 500
  norm_num [*, h₂ _ le_rfl] <;> ring

  have h_t4_div : t 4 = ((103 : ℚ) / 50) / 525
  norm_num [MulZeroClass.mul_zero, h₀, h₁, h₂] at *

  have h_t5_div : t 5 = ((5353 : ℚ) / 5250) / ((53 : ℚ) / 10)
  norm_num [h₀, h₁, h₂, *] at *

  have h_t6_div : t 6 = ((206 : ℚ) / 105) / ((103 : ℚ) / 1050)
  norm_num [h_t3_div,h_t4_div,h_t5_div, h₂] at *

  have h_t7_final : t 7 = 21
  norm_num [*, division_def] at *

  have h_t6_eq_t1 : t 6 = t 1
  norm_num [h₀, h_t6_div]

  have h_t7_eq_t2 : t 7 = t 2
  linarith <;> norm_num <;>
  aesop

  have h_period : ∀ n ≥ 1, t (n + 5) = t n
  field_simp at * <;> norm_num at *
  set s := fun n : ℕ => t (n + 5)
  rintro (_|n)
  exact λ one_le_zero => (not_le_of_gt (by norm_num) one_le_zero).elim
  induction' n using Nat.twoStepInduction with n_n'
  <;> aesop

  have h_2020_rem : (2020 - 1) % 5 = 4
  norm_num
  <;> omega

  have h_t2020_is_t5 : t 2020 = t 5
  simp [h_period, h_t7_eq_t2, ← h_t4_div, h_2020_rem]

  have h_t2020_val : t 2020 = (101 : ℚ) / 525
  try norm_num [h_t5_div, h_t2020_is_t5]

  have h_coprime : Nat.Coprime 101 525
  norm_cast  at *

  have h_t2020_num : (t 2020).num = 101
  rewrite [h_t2020_val] <;> norm_cast

  have h_t2020_den : (t 2020).den = 525
  field_simp [h_t2020_val, h_coprime]  at h_t2020_num ⊢
  rw [Rat.den] <;> norm_cast at * <;> simp [h_coprime]

  have h_final_sum : ↑(t 2020).den + (t 2020).num = (525 : ℤ) + 101
  rw [h_t2020_num,  h_t2020_den] <;> norm_cast

  exact mod_cast h_final_sum
