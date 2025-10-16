import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem imo_1965_p2
  (x y z : ℝ)
  (a : ℕ → ℝ)
  (h₀ : 0 < a 0 ∧ 0 < a 4 ∧ 0 < a 8)
  (h₁ : a 1 < 0 ∧ a 2 < 0)
  (h₂ : a 3 < 0 ∧ a 5 < 0)
  (h₃ : a 6 < 0 ∧ a 7 < 0)
  (h₄ : 0 < a 0 + a 1 + a 2)
  (h₅ : 0 < a 3 + a 4 + a 5)
  (h₆ : 0 < a 6 + a 7 + a 8)
  (h₇ : a 0 * x + a 1 * y + a 2 * z = 0)
  (h₈ : a 3 * x + a 4 * y + a 5 * z = 0)
  (h₉ : a 6 * x + a 7 * y + a 8 * z = 0) :
  x = 0 ∧ y = 0 ∧ z = 0 := by

  have abs_inequality_from_eq1 : |a 0 * x| ≤ |a 1 * y| + |a 2 * z|
  cases' abs_cases (a 0 * x) with h₁₀ h₁₀ <;> cases' abs_cases (a 1 * y) with h₁₁ h₁₁ <;> cases' abs_cases (a 2 * z) with h₁₂ h₁₂ <;>
    linarith

  have abs_inequality_from_eq2 : |a 4 * y| ≤ |a 3 * x| + |a 5 * z|
  have abs_inequality_from_eq2 := eq_sub_of_add_eq h₉
  apply le_of_not_lt
  rw [add_comm] at *
  cases abs_cases (a 5 * z) <;> cases abs_cases (a 3 * x) <;> cases abs_cases (a 4 * y) <;>linarith

  have abs_inequality_from_eq3 : |a 8 * z| ≤ |a 6 * x| + |a 7 * y|
  have abs_inequality_from_eq3:= eq_sub_of_add_eq' h₉
  norm_num [abs_inequality_from_eq3 ]
  simp [add_comm,← sub_eq_add_neg]
  rw[abs_sub_comm]
  rw[←add_zero (|a 6 * x|)]
  simp [abs_sub_comm, add_comm, add_left_comm, add_assoc, *, mul_comm, mul_assoc, mul_left_comm]
  simpa [← mul_assoc, abs_mul] using (abs_add (x * a 6) (y * a 7))

  have x_max_le_self : (|x| ≥ |y| ∧ |x| ≥ |z|) → |a 0| * |x| ≤ (|a 1| + |a 2|) * |x|
  simp [add_mul, abs_mul]
  focus any_goals aesop (add simp [abs_mul])
  simp_all [abs_of_pos,abs_of_neg]
  rw [mul_comm] at * <;> nlinarith

  have y_max_le_self : (|y| ≥ |x| ∧ |y| ≥ |z|) → |a 4| * |y| ≤ (|a 3| + |a 5|) * |y|
  aesop (add simp [abs_mul])
  nlinarith [abs_nonneg (a 3), abs_nonneg (a 5)]

  have z_max_le_self : (|z| ≥ |x| ∧ |z| ≥ |y|) → |a 8| * |z| ≤ (|a 6| + |a 7|) * |z|
  aesop (add simp [abs_mul])
  apply _root_.le_of_sub_nonneg
  rewrite [← sub_nonneg]
  set y := |z|
  nontriviality
  simp [abs_of_pos, abs_of_neg, *] at *
  nlinarith [_root_.abs_nonneg x,  _root_.abs_nonneg z ]

  have sign_identities_row1 : |a 0| = a 0 ∧ |a 1| = -a 1 ∧ |a 2| = -a 2
  aesop
    (add simp [abs_of_pos, abs_of_neg])

  have sign_identities_row2 : |a 4| = a 4 ∧ |a 3| = -a 3 ∧ |a 5| = -a 5
  norm_num [abs_of_pos, abs_of_neg, h₀, h₁, h₂, h₃]

  have sign_identities_row3 : |a 8| = a 8 ∧ |a 6| = -a 6 ∧ |a 7| = -a 7
  refine ⟨abs_of_pos h₀.2.2, abs_of_neg ?_, abs_of_neg ?_⟩ <;> linarith

  have contradiction_from_x_max : (|x| ≥ |y| ∧ |x| ≥ |z|) ∧ x ≠ 0 → a 0 + a 1 + a 2 ≤ 0
  rintro ⟨h, k⟩
  have lx : 0 < |x| := by simp [abs_pos, k]
  apply le_of_not_lt
  unhygienic nlinarith [abs_mul (a 0) x, abs_mul (a 1) y, abs_mul (a 2) z, x_max_le_self h]

  have contradiction_from_y_max : (|y| ≥ |x| ∧ |y| ≥ |z|) ∧ y ≠ 0 → a 3 + a 4 + a 5 ≤ 0
  case _ =>
    intro H
    have apply_ineq := y_max_le_self H.1
    simp_all
    nlinarith

  have contradiction_from_z_max : (|z| ≥ |x| ∧ |z| ≥ |y|) ∧ z ≠ 0 → a 6 + a 7 + a 8 ≤ 0
  intros contradiction_from_z_max
  simp_all <;> try linarith

  have x_max_implies_x_is_zero : (|x| ≥ |y| ∧ |x| ≥ |z|) → x = 0
  contrapose! contradiction_from_x_max
  on_goal 1 =>
    aesop

  have y_max_implies_y_is_zero : (|y| ≥ |x| ∧ |y| ≥ |z|) → y = 0
  contrapose! contradiction_from_y_max
  try simp_all

  have z_max_implies_z_is_zero : (|z| ≥ |x| ∧ |z| ≥ |y|) → z = 0
  contrapose!  contradiction_from_z_max
  first|simp_all|contrapose contradiction_from_z_max

  have all_zero_if_x_is_max : (|x| ≥ |y| ∧ |x| ≥ |z|) → y = 0 ∧ z = 0
  repeat' intro p_max; aesop

  have max_abs_case_disjunction : (|x| ≥ |y| ∧ |x| ≥ |z|) ∨ (|y| ≥ |x| ∧ |y| ≥ |z|) ∨ (|z| ≥ |x| ∧ |z| ≥ |y|)
  by_contra no_max
  simp only [not_or, not_and_or, not_le] at  no_max
  rcases no_max with ⟨c₁, c₂, c₃⟩
  cases c₁ <;> cases c₂ <;> cases c₃ <;>
      linarith!

  rcases max_abs_case_disjunction with (h | h | h)
  have x_eq_zero := x_max_implies_x_is_zero h
  simpa [x_eq_zero]
    using all_zero_if_x_is_max h
  have yy := y_max_implies_y_is_zero h
  simp [yy] at *
  obtain ⟨hx, hz⟩ := h <;> constructor <;> assumption
  have k := z_max_implies_z_is_zero h
  simp [k] at *
  norm_num [h.1, h.2, abs_inequality_from_eq1, abs_inequality_from_eq2] at *
