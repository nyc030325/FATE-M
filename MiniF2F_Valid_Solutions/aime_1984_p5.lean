import Mathlib
open BigOperators Real Nat Topology

theorem aime_1984_p5 (a b : ℝ) (h : 0 < a ∧ 0 < b) (h₀ : Real.logb 8 a + Real.logb 4 (b ^ 2) = 5)
  (h₁ : Real.logb 8 b + Real.logb 4 (a ^ 2) = 7) : a * b = 512 := by

  rcases h with ⟨_root_.h_a, _root_.h_b⟩
  field_simp [logb] at h₀ h₁ <;> ring
  rw [← Real.exp_log (show 0 < 512 by norm_num)]
  rw [← Real.exp_log (by positivity : 0 < a * b), eq_comm]
  field_simp [show (512 : ℝ) = 2 ^ 9 by norm_cast, Real.log_mul]
  field_simp [show (4 : ℝ) = 2 ^ 2 by norm_cast, show (8 : ℝ) = 2 ^ 3 by norm_cast,
    Real.log_pow] at h₀ h₁ ⊢ <;> nlinarith [Real.log_pos (by norm_cast : (1 : ℝ) < 2)]
