import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_149 (f : ℝ → ℝ) (h₀ : ∀ x < -5, f x = x ^ 2 + 5)
  (h₁ : ∀ x ≥ -5, f x = 3 * x - 8) (h₂ : Fintype (f ⁻¹' {10})) :
  (∑ k in (f ⁻¹' {10}).toFinset, k) = 6 := by

  suffices h : (f ⁻¹' {10}) = {6} by simp [h] at *
  ext a <;> aesop
  cases lt_or_le a (-5) <;> simp_all
  any_goals specialize h₁ 6 (by norm_num1); aesop
  exacts [(by nlinarith), (by linarith), (by norm_num)]