import Mathlib
open BigOperators Real Nat Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem amc12b_2021_p1 (S : Finset ℤ) (h₀ : ∀ x : ℤ, x ∈ S ↔ ↑(abs x) < 3 * Real.pi) :
  S.card = 19 := by
  
  have := h₀ (-2)
  simp_all [Real.pi_gt_three]
  have  : S = Finset.Icc (-9) 9
  rw [Finset.ext_iff]
  any_goals simp_all [pi_gt_three]
  refine' fun a => ⟨fun H => _, fun H => _⟩
  cases abs_cases (a : ℝ)  <;> constructor <;> contrapose  H
  all_goals norm_cast at *
  any_goals aesop (add simp [abs_eq_max_neg])
  all_goals norm_cast <;> try linarith [Real.pi_le_four]
  any_goals rw [← Rat.cast_ofNat]
  all_goals norm_cast at * ; try linarith [Real.pi_gt_three]
  any_goals norm_num [ Real.pi_pos]
  all_goals simp_all [Real.pi_pos, Real.pi_le_four]; norm_cast
  any_goals erw [← not_lt]; norm_cast
  all_goals rw [← not_le]
  all_goals simp [Real.pi_le_four, h₀] at * <;> norm_num
  repeat' interval_cases a <;> norm_num [Real.pi_le_four, Real.pi_pos, Real.pi_gt_three]
  any_goals nlinarith [pi_gt_three]
  all_goals induction a
  any_goals norm_num at*
  any_goals nth_rw 1 [← zero_add (3 * Real.pi)]
  all_goals cases ‹ℕ› <;> norm_cast <;> simp_all [Real.pi_gt_three]
  all_goals induction ‹ℕ› <;> norm_num [Real.pi_le_four] at *
  any_goals norm_cast at *
  all_goals simp_all [Nat.cast_add, Nat.cast_one]; try linarith [Real.pi_gt_three]
  any_goals simp_all [mul_comm, mul_assoc, mul_left_comm]
  all_goals cases ‹ℕ›
  any_goals norm_cast at*
  all_goals simp_all [Real.pi_le_four]
  all_goals cases ‹ℕ›
  any_goals norm_cast at*
  all_goals cases ‹ℕ›
  any_goals aesop (add simp Int.negSucc_eq)
  all_goals cases n <;> try simp_all [Real.pi_le_four] <;> linarith [Real.pi_le_four]
  on_goal 1 => rw [show (9 : ℕ) = 5 + 4 by norm_cast] at H
  all_goals try apply le_of_not_lt
  all_goals push_cast at *; contrapose a; norm_num
  any_goals norm_cast at *; simp_all [Real.pi_gt_three]
  any_goals repeat' constructor  
  all_goals norm_cast
  repeat' simp [Real.pi_gt_three] at * <;> try linarith
  any_goals contrapose a ; norm_cast at a ⊢
  repeat' interval_cases ‹ℕ› <;> norm_num [Real.pi_gt_three]
  any_goals apply le_of_lt; norm_cast
  any_goals repeat' linarith [Real.pi_le_four]
  all_goals have : Real.pi < 3.1416 := Real.pi_lt_31416
  any_goals rw [← sub_pos] at this; ring_nf at* <;> linarith [Real.pi_gt_three]