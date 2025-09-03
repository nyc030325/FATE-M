import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2002_p12 (f : ℝ → ℝ) (k : ℝ) (a b : ℕ) (h₀ : ∀ x, f x = x ^ 2 - 63 * x + k)
  (h₁ : f a = 0 ∧ f b = 0) (h₂ : a ≠ b) (h₃ : Nat.Prime a ∧ Nat.Prime b) : k = 122 := by

  cases' h₃ with prime_a prime_b
  have sqr_a := prime_a.eq_two_or_odd <;> have sqr_b := prime_b.eq_two_or_odd
  rcases sqr_a <;>  rcases sqr_b <;> aesop
  any_goals nlinarith [show (2 : ℝ) = 2 from rfl]
  have  : (a - b : ℝ) * (a + b - 63 : ℝ) = 0 := by nlinarith
  norm_cast at h h_1 this
  simp_all [Int.subNatNat_eq_coe]
  norm_cast at *
  cases' this with this this <;> norm_num [Int.subNatNat_eq_coe] at * <;>
    have h := sq_nonneg a <;>
    have h := sq_nonneg b <;> omega