import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_482 (m n : ℕ) (k : ℝ) (f : ℝ → ℝ) (h₀ : Nat.Prime m) (h₁ : Nat.Prime n)
  (h₂ : ∀ x, f x = x ^ 2 - 12 * x + k) (h₃ : f m = 0) (h₄ : f n = 0) (h₅ : m ≠ n) : k = 35 := by

  simp_rw [h₂] at h₃ h₄
  have:(m - n) * (m + n - 12 : ℝ) = 0 := by nlinarith
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg] at this
  cases this <;>norm_cast at *
  have a : n < 12 := by linarith [h₀.pos, h₁.pos]
  interval_cases n <;> simp_all (config := {decide := true }) <;>ring_nf at h₃ h₄ ⊢ <;> rw [eq_comm] <;>nlinarith