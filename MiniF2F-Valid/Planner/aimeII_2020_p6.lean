import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem aimeII_2020_p6 (t : ℕ → ℚ) (h₀ : t 1 = 20) (h₁ : t 2 = 21)
  (h₂ : ∀ n ≥ 3, t n = (5 * t (n - 1) + 1) / (25 * t (n - 2))) :
  ↑(t 2020).den + (t 2020).num = 626 := by

  have h_t3_div : t 3 = (106 : ℚ) / 500 := by
    norm_num[*, h₁]

  have h_t4_div : t 4 = ((103 : ℚ) / 50) / 525 := by
    norm_num[*, h_t3_div] at *

  have h_t5_div : t 5 = ((5353 : ℚ) / 5250) / ((53 : ℚ) / 10) := by
    norm_num [*, h₂] at * <;> ring

  have h_t6_div : t 6 = ((206 : ℚ) / 105) / ((103 : ℚ) / 1050) := by
    norm_num [h₀, h₁, h_t4_div, h_t5_div, h₂] at * <;> ring

  have h_t7_final : t 7 = 21 := by
    all_goals norm_num [h₀, h₁, h₂, h_t3_div, h_t4_div, h_t5_div, h_t6_div]

  have h_t6_eq_t1 : t 6 = t 1 := by
    norm_num [ h₀, h_t6_div]

  have h_t7_eq_t2 : t 7 = t 2 := by
    norm_num only [ *, div_eq_mul_inv] at *

  have h_period : ∀ n ≥ 1, t (n + 5) = t n := by
    rintro (_|n) ha
    simp at ha ⊢ <;> (try linarith)
    induction' n using Nat.twoStepInduction with n ihn
    norm_num [h_t6_eq_t1, h_t7_eq_t2, ‹_›]
    norm_num[*, add_assoc] <;> tauto
    simp_all [sq]

  have h_2020_rem : (2020 - 1) % 5 = 4 := by
    simp

  have h_t2020_is_t5 : t 2020 = t 5 := by
    rewrite [← Nat.add_sub_of_le (by omega : 1 ≤ 2020)]
    simp [add_comm, h_period] <;> aesop

  have h_t2020_val : t 2020 = (101 : ℚ) / 525 := by
    norm_num [h_t2020_is_t5,h_t5_div]

  have h_coprime : Nat.Coprime 101 525 := by
    norm_num    <;> rfl

  have h_t2020_num : (t 2020).num = 101 := by
    on_goal 1 =>
      rw [h_t2020_val]
      norm_cast

  have h_t2020_den : (t 2020).den = 525 := by
    classical
      rw [h_t2020_val]
      rfl

  have h_final_sum : ↑(t 2020).den + (t 2020).num = (525 : ℤ) + 101 := by
    try simp [h_t2020_num, h_t2020_den]

  simpa [h_t2020_num] using h_final_sum
