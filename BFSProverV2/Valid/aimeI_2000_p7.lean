import Mathlib
open BigOperators Real Nat Topology

theorem aimeI_2000_p7 (x y z : ℝ) (m : ℚ) (h₀ : 0 < x ∧ 0 < y ∧ 0 < z) (h₁ : x * y * z = 1)
  (h₂ : x + 1 / z = 5) (h₃ : y + 1 / x = 29) (h₄ : z + 1 / y = m) (h₅ : 0 < m) :
  ↑m.den + m.num = 5 := by

  rcases h₀ with ⟨hx, hy, hz⟩
  field_simp at h₁ h₂ h₃ h₄ <;> norm_cast at *
  replace h₄ := eq_sub_of_add_eq h₄
  have : x = 1 / 5
  any_goals first | nlinarith | field_simp
  field_simp [this] at * <;> norm_cast at *
  have h₄ : y = 24 := by linarith
  aesop (add simp [h₄, mul_comm])
  norm_cast  at *
  classical
    have : m = 6 / 24 := by norm_num <;> linarith
    rw [this]
    norm_cast <;> ring