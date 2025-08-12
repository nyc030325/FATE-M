import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2016_p2 (x : ℝ) (h₀ : (10 : ℝ) ^ x * 100 ^ (2 * x) = 1000 ^ 5) : x = 3 := by

  have a := congr_arg Real.log h₀
  field_simp [Real.log_mul, Real.log_rpow] at a <;> ring_nf at a ⊢
  field_simp [show (100 : ℝ) = 10 ^ 2 by norm_cast, show (1000 : ℝ) = 10 ^ 3 by norm_cast] at a <;>
         nlinarith [Real.log_pos (by norm_cast : (1 : ℝ) < 10)]