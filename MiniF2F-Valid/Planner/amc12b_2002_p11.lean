import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem amc12b_2002_p11 (a b : ℕ) (h₀ : Nat.Prime a) (h₁ : Nat.Prime b) (h₂ : Nat.Prime (a + b))
  (h₃ : Nat.Prime (a - b)) : Nat.Prime (a + b + (a - b + (a + b))) := by

  have h_target_simpl : a + b + (a - b + (a + b)) = 3 * a + b := by
    have hab := h₃.eq_two_or_odd
    rewrite [mul_comm] <;> omega

  have h_a_sub_b_ge_2 : a - b ≥ 2 := by
    contrapose! h₃
    interval_cases ab : a - b <;> simp_all (config := {decide := true})

  have h_a_gt_b : b < a := by
    have hn : a ≥ b + 2 := by omega
    linarith [h_a_sub_b_ge_2] <;> aesop

  have h_a_plus_b_ge_5 : a + b ≥ 5 := by
    first
    | linarith
    | have h_b_ge_2 := Nat.Prime.two_le h₁
      omega

  have h_both_not_odd : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
    intro h_mod_2
    obtain ⟨_⟩ := h_mod_2
    have h_end := h₃.eq_two_or_odd <;> have h_s_end := h₂.eq_two_or_odd <;> omega

  have h_one_must_be_2 : a = 2 ∨ b = 2 := by
    rcases Nat.Prime.eq_two_or_odd h₀ with (rfl | h_a_odd) <;>
        rcases Nat.Prime.eq_two_or_odd h₁ with (rfl | h_b_odd) <;>
        simp_all <;>
        omega

  have h_a_ne_2 : a ≠ 2 := by
    first | omega | aesop

  have h_b_eq_2 : b = 2 := by
    cases' h_one_must_be_2 with h h <;> rw [eq_comm] <;> simp_all

  have h_a_prime_ge_3 : Nat.Prime a ∧ 3 ≤ a := by
    exact ⟨h₀, by omega⟩

  have h_a_minus_2_prime : Nat.Prime (a - 2) := by
    cases' h_a_prime_ge_3 with h_a_prime h_a_ge_3
    revert h_a_ge_3
    cases' a with a <;> aesop

  have h_a_plus_2_prime : Nat.Prime (a + 2) := by
    rcases a with (_ | _ | _ | a) <;> try simp_all

  have h_a_ne_3 : a ≠ 3 := by
    rintro rfl
    norm_num [Nat.add_comm] at *
      <;> simp_all

  have h_triplet_divisible_by_3 : (a - 2) % 3 = 0 ∨ a % 3 = 0 ∨ (a + 2) % 3 = 0 := by
    rw [Nat.prime_def_lt] at h_a_plus_2_prime <;> omega

  have h_a_not_div_by_3 : a % 3 ≠ 0 := by
    simp_all[Nat.prime_def_lt']
    obtain ⟨_, hn⟩ := h₀
    contrapose! hn
    use 3  <;> try {revert a; omega}

  have h_a_plus_2_not_div_by_3 : (a + 2) % 3 ≠ 0 := by
    rewrite [Nat.prime_def_lt] at h_a_plus_2_prime
    cases' h_a_minus_2_prime with h_p_1 h_p_2
    first | omega | rewrite [Nat.isUnit_iff] at *
    cases' h_a_plus_2_prime with h h'
    have h'_3  := h' 3 <;>
        omega

  have h_a_minus_2_is_div_by_3 : (a - 2) % 3 = 0 := by
    revert h_triplet_divisible_by_3 h_a_not_div_by_3 h_a_plus_2_not_div_by_3 <;>
        omega

  have h_a_minus_2_eq_3 : a - 2 = 3 := by
    rewrite [Nat.prime_def_lt] at h_a_minus_2_prime
    replace h_a_minus_2_prime := h_a_minus_2_prime.right 3 <;> omega

  have h_a_eq_5 : a = 5 := by
    case _ =>
      have h_a_eq_5 : a = 5 := by omega
      assumption

  have h_final_value_calc : 3 * a + b = 3 * 5 + 2 := by
    norm_num only [h_a_eq_5, h_b_eq_2 ]

  have h_final_value_is_17 : 3 * a + b = 17 := by
    simpa [*]

  have h_17_is_prime : Nat.Prime 17 := by
    first | norm_num1 | decide

  simp_all []
