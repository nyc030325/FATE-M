import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem amc12a_2008_p15 (k : ℕ) (h₀ : k = 2008 ^ 2 + 2 ^ 2008) : (k ^ 2 + 2 ^ k) % 10 = 6 := by

  have h_goal_mod_distrib : (k ^ 2 + 2 ^ k) % 10 = (k ^ 2 % 10 + 2 ^ k % 10) % 10 := by
    rw[Nat.add_mod]

  have h_k_def_mod_10 : k % 10 = (2008 ^ 2 + 2 ^ 2008) % 10 := by
    simp [h₀, pow_add, pow_mul , Nat.add_mod, Nat.mul_mod, Nat.pow_mod ]

  have h_k_mod_10_distrib : (2008 ^ 2 + 2 ^ 2008) % 10 = (2008 ^ 2 % 10 + 2 ^ 2008 % 10) % 10 := by
    simp [Nat.pow_mod, Nat.add_mod] <;>
    omega

  have h_2008_mod_10 : 2008 % 10 = 8 := by
    norm_num
    <;>
    rw [pow_succ]
    <;> norm_num

  have h_2008_sq_mod_10 : 2008 ^ 2 % 10 = 4 := by
    rw [Nat.pow_mod, h_2008_mod_10]

  have h_2008_mod_4 : 2008 % 4 = 0 := by
    norm_num

  have h_2008_pos : 0 < 2008 := by
    omega

  have h_pow_2_cycle : ∀ n : ℕ, 0 < n → n % 4 = 0 → 2 ^ n % 10 = 6 := by
    intro n npos nzero_mod_four
    obtain ⟨m, (rfl : n = 4 * m)⟩ := Nat.dvd_of_mod_eq_zero nzero_mod_four
    nth_rewrite 1 [Nat.pow_mul]
    have hn_mod_10 : (2 ^ 4) ^ m % 10 = 6
    simp [Nat.pow_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num  at *
    induction npos <;> simp [*, Nat.pow_add, Nat.pow_one]
    simp [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, *] at *
    apply hn_mod_10

  have h_2_pow_2008_mod_10 : 2 ^ 2008 % 10 = 6 := by
    rw [h_pow_2_cycle 2008 ] <;> omega

  have h_k_mod_10_val : k % 10 = (4 + 6) % 10 := by
    simp [h_k_def_mod_10, h_2_pow_2008_mod_10, h_2008_sq_mod_10, h_k_mod_10_distrib]

  have h_k_mod_10_is_0 : k % 10 = 0 := by
    simp [h_k_mod_10_val] <;>try linarith

  have h_k_sq_mod_10 : k ^ 2 % 10 = 0 := by
    rw [Nat.pow_mod] <;> (try simp [pow_two, h_k_mod_10_is_0])

  have h_k_def_mod_4 : k % 4 = (2008 ^ 2 + 2 ^ 2008) % 4 := by
    rw [h₀]

  have h_k_mod_4_distrib : (2008 ^ 2 + 2 ^ 2008) % 4 = (2008 ^ 2 % 4 + 2 ^ 2008 % 4) % 4 := by
    apply Nat.add_mod

  have h_2008_sq_mod_4 : 2008 ^ 2 % 4 = 0 := by
    all_goals
      try           norm_num
      (repeat    ring_nf)

  have h_2008_ge_2 : 2 ≤ 2008 := by
    norm_num

  have h_2_pow_ge_2_mod_4_is_0 : ∀ n : ℕ, 2 ≤ n → 2 ^ n % 4 = 0 := by
    intro n h
      <;> induction h <;> simp [*, pow_succ, Nat.mul_mod]

  have h_2_pow_2008_mod_4 : 2 ^ 2008 % 4 = 0 := by
    exact h_2_pow_ge_2_mod_4_is_0 2008 h_2008_ge_2

  have h_k_mod_4_val : k % 4 = (0 + 0) % 4 := by
    rw [h_k_def_mod_4,
        h_k_mod_4_distrib,
        h_2008_sq_mod_4,
        h_2_pow_2008_mod_4]

  have h_k_mod_4_is_0 : k % 4 = 0 := by
    simp at h_k_mod_4_val <;> tauto

  have h_k_pos : 0 < k := by
    omega

  have h_2_pow_k_mod_10 : 2 ^ k % 10 = 6 := by
    apply h_pow_2_cycle k (by linarith) h_k_mod_4_is_0

  have h_final_sum : (k ^ 2 % 10 + 2 ^ k % 10) % 10 = (0 + 6) % 10 := by
    rw [h_k_sq_mod_10,h_2_pow_k_mod_10]

  have h_final_val : (0 + 6) % 10 = 6 := by
    norm_num at * <;>
    omega

  rw [h_goal_mod_distrib, h_final_sum, h_final_val]
