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


theorem amc12b_2002_p11 (a b : ℕ) (h₀ : Nat.Prime a) (h₁ : Nat.Prime b) (h₂ : Nat.Prime (a + b))
  (h₃ : Nat.Prime (a - b)) : Nat.Prime (a + b + (a - b + (a + b))) := by'

  suffices h_target_simpl : a + b + (a - b + (a + b)) = 3 * a + b
  suffices h_a_sub_b_ge_2 : a - b ≥ 2
  suffices h_a_gt_b : b < a
  suffices h_a_plus_b_ge_5 : a + b ≥ 5
  suffices h_both_not_odd : ¬ (a % 2 = 1 ∧ b % 2 = 1)
  suffices h_one_must_be_2 : a = 2 ∨ b = 2
  suffices h_a_ne_2 : a ≠ 2
  suffices h_b_eq_2 : b = 2
  suffices h_a_prime_ge_3 : Nat.Prime a ∧ 3 ≤ a
  suffices h_a_minus_2_prime : Nat.Prime (a - 2)
  suffices h_a_plus_2_prime : Nat.Prime (a + 2)
  suffices h_a_ne_3 : a ≠ 3
  suffices h_triplet_divisible_by_3 : (a - 2) % 3 = 0 ∨ a % 3 = 0 ∨ (a + 2) % 3 = 0
  suffices h_a_not_div_by_3 : a % 3 ≠ 0
  suffices h_a_plus_2_not_div_by_3 : (a + 2) % 3 ≠ 0
  suffices h_a_minus_2_is_div_by_3 : (a - 2) % 3 = 0
  suffices h_a_minus_2_eq_3 : a - 2 = 3
  suffices h_a_eq_5 : a = 5
  suffices h_final_value_calc : 3 * a + b = 3 * 5 + 2
  suffices h_final_value_is_17 : 3 * a + b = 17
  suffices h_17_is_prime : Nat.Prime 17

  simp_all []
  first | norm_num1 | decide
  simpa [*]
  norm_num only [h_a_eq_5, h_b_eq_2 ]
  case _ =>
    have h_a_eq_5 : a = 5 := by omega
    assumption
  rewrite [Nat.prime_def_lt] at h_a_minus_2_prime
  replace h_a_minus_2_prime := h_a_minus_2_prime.right 3 <;> omega
  revert h_triplet_divisible_by_3 h_a_not_div_by_3 h_a_plus_2_not_div_by_3 <;>
      omega
  rewrite [Nat.prime_def_lt] at h_a_plus_2_prime
  cases' h_a_minus_2_prime with h_p_1 h_p_2
  first | omega | rewrite [Nat.isUnit_iff] at *
  cases' h_a_plus_2_prime with h h'
  have h'_3  := h' 3 <;>
      omega
  simp_all[Nat.prime_def_lt']
  obtain ⟨_, hn⟩ := h₀
  contrapose! hn
  use 3  <;> try {revert a; omega}
  rw [Nat.prime_def_lt] at h_a_plus_2_prime <;> omega
  rintro rfl
  norm_num [Nat.add_comm] at *
    <;> simp_all
  rcases a with (_ | _ | _ | a) <;> try simp_all
  cases' h_a_prime_ge_3 with h_a_prime h_a_ge_3
  revert h_a_ge_3
  cases' a with a <;> aesop
  exact ⟨h₀, by omega⟩
  cases' h_one_must_be_2 with h h <;> rw [eq_comm] <;> simp_all
  first | omega | aesop
  rcases Nat.Prime.eq_two_or_odd h₀ with (rfl | h_a_odd) <;>
      rcases Nat.Prime.eq_two_or_odd h₁ with (rfl | h_b_odd) <;>
      simp_all <;>
      omega
  intro h_mod_2
  obtain ⟨_⟩ := h_mod_2
  have h_end := h₃.eq_two_or_odd <;> have h_s_end := h₂.eq_two_or_odd <;> omega
  first
  | linarith
  | have h_b_ge_2 := Nat.Prime.two_le h₁
    omega
  have hn : a ≥ b + 2 := by omega
  linarith [h_a_sub_b_ge_2] <;> aesop
  contrapose! h₃
  interval_cases ab : a - b <;> simp_all (config := {decide := true})
  have hab := h₃.eq_two_or_odd
  rewrite [mul_comm] <;> omega
