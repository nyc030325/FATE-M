import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_530 (n k : ℕ) (h : 0 < n ∧ 0 < k) (h₀ : (n : ℝ) / k < 6)
  (h₁ : (5 : ℝ) < n / k) : 22 ≤ Nat.lcm n k / Nat.gcd n k := by

  have hn_pos : 0 < n := by
    simp_all

  have hk_pos : 0 < k := by
    exact_mod_cast by linarith

  have h_gcd_pos : 0 < n.gcd k := by
    classical
      simp_all
    classical
      apply Nat.gcd_pos_of_pos_left
      positivity

  have h_gcd_dvd_n : n.gcd k ∣ n := by
    exact
      Nat.gcd_dvd_left n k

  have h_gcd_dvd_k : n.gcd k ∣ k := by
    exact Nat.gcd_dvd_right n k

  have h_lcm_mul_gcd : n.lcm k * n.gcd k = n * k := by
    rw    [Nat.lcm]
    rewrite [Nat.div_mul_cancel]
    norm_cast at h₀ h₁ <;>try {linarith}
    exact Dvd.dvd.mul_right h_gcd_dvd_n k

  have h_target_rewrite : n.lcm k / n.gcd k = (n / n.gcd k) * (k / n.gcd k) := by
    rw [Nat.div_mul_div_comm h_gcd_dvd_n  h_gcd_dvd_k]
    nth_rw 1 [← h_lcm_mul_gcd]
    generalize h_gcd : n.gcd k = gcd
    rw [Nat.mul_div_mul_right] <;> simp [h_gcd.symm]
    apply h_gcd_pos

  have h_coprime_divs : Nat.Coprime (n / n.gcd k) (k / n.gcd k) := by
    have last  : Nat.Coprime (n / n.gcd k) (k / n.gcd k)
    rewrite [Nat.Coprime]
    apply Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero h_gcd_pos.ne') <;>
        rwa [Nat.div_gcd_eq_one_iff_dvd]
    exact last

  have h_k_div_gcd_pos : 0 < k / n.gcd k := by
    try apply Nat.div_pos; try exact h_gcd_dvd_k
    apply Nat.gcd_le_right <;> try assumption
    exact h_gcd_pos

  have h_n_div_gcd_pos : 0 < n / n.gcd k := by
    apply Nat.div_pos (Nat.le_of_dvd hn_pos h_gcd_dvd_n) h_gcd_pos

  have h_k_div_gcd_pos_real : 0 < (↑(k / n.gcd k) : ℝ) := by
    exact_mod_cast h_k_div_gcd_pos

  have h_n_div_k_rewrite : (↑n : ℝ) / (↑k : ℝ) = (↑(n / n.gcd k) : ℝ) / (↑(k / n.gcd k) : ℝ) := by
    field_simp

  have h_ineq_divs_1 : 5 < (↑(n / n.gcd k) : ℝ) / (↑(k / n.gcd k) : ℝ) := by
    rwa [← h_n_div_k_rewrite]

  have h_ineq_divs_2 : (↑(n / n.gcd k) : ℝ) / (↑(k / n.gcd k) : ℝ) < 6 := by
    rwa [← h_n_div_k_rewrite ]

  have h_ineq_cross_mul_1 : (5 : ℝ) * ↑(k / n.gcd k) < ↑(n / n.gcd k) := by
    apply (lt_div_iff h_k_div_gcd_pos_real).mp at h_ineq_divs_1
    repeat assumption

  have h_ineq_cross_mul_2 : ↑(n / n.gcd k) < (6 : ℝ) * ↑(k / n.gcd k) := by
    rw [div_lt_iff] at h_ineq_divs_2
    exact h_ineq_divs_2
    exact h_k_div_gcd_pos_real

  have h_ineq_nat_1 : (5 : ℕ) * (k / n.gcd k) < n / n.gcd k := by
    norm_cast at h_ineq_cross_mul_1

  have h_ineq_nat_2 : n / n.gcd k < (6 : ℕ) * (k / n.gcd k) := by
    norm_cast at h_ineq_cross_mul_2

  have h_k_div_gcd_ne_one : k / n.gcd k ≠ 1 := by
    apply Ne.symm
    linarith

  have h_k_div_gcd_ge_two : 2 ≤ k / n.gcd k := by
    first | omega | apply Nat.succ_le_of_lt

  have h_a_lower_bound : (5 : ℕ) * (k / n.gcd k) + 1 ≤ n / n.gcd k := by
    linarith

  have h_prod_lower_bound : ((5 : ℕ) * (k / n.gcd k) + 1) * (k / n.gcd k) ≤ (n / n.gcd k) * (k / n.gcd k) := by
    gcongr

  have h_prod_lower_bound_expanded : (5 : ℕ) * (k / n.gcd k) ^ 2 + (k / n.gcd k) ≤ (n / n.gcd k) * (k / n.gcd k) := by
    nlinarith

  have h_case_b_eq_2 : k / n.gcd k = 2 → n / n.gcd k = 11 := by
    intro h_k_div_gcd_eq_two
    rw [h_k_div_gcd_eq_two] at h_ineq_nat_1 h_ineq_nat_2
    rewrite [h_k_div_gcd_eq_two] at h_prod_lower_bound_expanded
    norm_num [h_k_div_gcd_eq_two] at * <;>omega

  have h_case_b_eq_2_prod_is_22 : k / n.gcd k = 2 → (n / n.gcd k) * (k / n.gcd k) = 22 := by
    intros h_div_eq_two <;> rw [h_case_b_eq_2 h_div_eq_two, h_div_eq_two] <;> norm_num

  have h_case_b_ge_3_implies_b_sq_ge_9 : 3 ≤ k / n.gcd k → 9 ≤ (k / n.gcd k) ^ 2 := by
    intro h_target
    nlinarith

  have h_case_b_ge_3_implies_prod_ge_48 : 3 ≤ k / n.gcd k → 48 ≤ (n / n.gcd k) * (k / n.gcd k) := by
    intro h_start
    nlinarith [ h_case_b_ge_3_implies_b_sq_ge_9 h_start]

  have h_48_ge_22 : (22 : ℕ) ≤ 48 := by
    norm_num

  rw [h_target_rewrite]
  cases lt_or_le (k / n.gcd k) 3 <;> try {omega}
