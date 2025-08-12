import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_59 (b : ℝ) (h₀ : (4 : ℝ) ^ b + 2 ^ 3 = 12) : b = 1 := by

  classical
      have hb : (4 : ℝ) ^ b = 4 := by linarith
      apply_fun Real.log at hb
      field_simp [Real.log_rpow] at hb 
      ring_nf at hb
      norm_cast at hb