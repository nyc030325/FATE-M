import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem amc12a_2008_p15 (k : ℕ) (h₀ : k = 2008 ^ 2 + 2 ^ 2008) : (k ^ 2 + 2 ^ k) % 10 = 6 := by

  have h_goal_mod_distrib : (k ^ 2 + 2 ^ k) % 10 = (k ^ 2 % 10 + 2 ^ k % 10) % 10
  simp[add_comm]

  have h_k_def_mod_10 : k % 10 = (2008 ^ 2 + 2 ^ 2008) % 10
  rw [h₀]

  have h_k_mod_10_distrib : (2008 ^ 2 + 2 ^ 2008) % 10 = (2008 ^ 2 % 10 + 2 ^ 2008 % 10) % 10
  exact rfl<;> ring

  have h_2008_mod_10 : 2008 % 10 = 8
  norm_num              <;> norm_cast

  have h_2008_sq_mod_10 : 2008 ^ 2 % 10 = 4
  simp [pow_two,
  Nat.mul_mod,
  h_2008_mod_10]

  have h_2008_mod_4 : 2008 % 4 = 0
  norm_num

  have h_2008_pos : 0 < 2008
  omega

  have h_pow_2_cycle : ∀ n : ℕ, 0 < n → n % 4 = 0 → 2 ^ n % 10 = 6
  intro n n_pos n_mod_4
  have  : 4 ∣ n
  exact Nat.dvd_of_mod_eq_zero n_mod_4
  obtain ⟨j, rfl⟩ := this
  simp [pow_mul, Nat.pow_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
  induction' j with i ih <;> simp [pow_succ, Nat.mul_mod]
  simp at n_pos
  cases' i with i_val
  simp at *
  norm_num at * <;> ring_nf <;> cases i_val <;> simp_all [pow_succ] <;> omega

  have h_2_pow_2008_mod_10 : 2 ^ 2008 % 10 = 6
  exact h_pow_2_cycle 2008 h_2008_pos h_2008_mod_4

  have h_k_mod_10_val : k % 10 = (4 + 6) % 10
  simpa  [h_2_pow_2008_mod_10, h_2008_sq_mod_10] using  h_k_def_mod_10

  have h_k_mod_10_is_0 : k % 10 = 0
  simp [Nat.add_mod, h_k_mod_10_val]

  have h_k_sq_mod_10 : k ^ 2 % 10 = 0
  rw [Nat.pow_mod, h_k_mod_10_is_0]

  have h_k_def_mod_4 : k % 4 = (2008 ^ 2 + 2 ^ 2008) % 4
  rw [h₀]

  have h_k_mod_4_distrib : (2008 ^ 2 + 2 ^ 2008) % 4 = (2008 ^ 2 % 4 + 2 ^ 2008 % 4) % 4
  exact Nat.add_mod ..

  have h_2008_sq_mod_4 : 2008 ^ 2 % 4 = 0
  apply Nat.pow_mod

  have h_2008_ge_2 : 2 ≤ 2008
  norm_cast

  have h_2_pow_ge_2_mod_4_is_0 : ∀ n : ℕ, 2 ≤ n → 2 ^ n % 4 = 0
  intro n h_n_ge_2
  induction h_n_ge_2
  <;> simp [*, pow_succ, Nat.mul_mod]

  have h_2_pow_2008_mod_4 : 2 ^ 2008 % 4 = 0
  exact h_2_pow_ge_2_mod_4_is_0 2008 (by linarith)

  have h_k_mod_4_val : k % 4 = (0 + 0) % 4
  rw [h_k_def_mod_4,h_k_mod_4_distrib,h_2008_sq_mod_4,h_2_pow_2008_mod_4]

  have h_k_mod_4_is_0 : k % 4 = 0
  simp [h_k_mod_4_val]

  have h_k_pos : 0 < k
  linarith

  have h_2_pow_k_mod_10 : 2 ^ k % 10 = 6
  exact h_pow_2_cycle k  h_k_pos  h_k_mod_4_is_0

  have h_final_sum : (k ^ 2 % 10 + 2 ^ k % 10) % 10 = (0 + 6) % 10
  rw [h_k_sq_mod_10, h_2_pow_k_mod_10]

  have h_final_val : (0 + 6) % 10 = 6
  norm_num

  exact Eq.trans  h_goal_mod_distrib  (Eq.trans h_final_sum  h_final_val )
