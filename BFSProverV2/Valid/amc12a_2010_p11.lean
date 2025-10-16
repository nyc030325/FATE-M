import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2010_p11 (x b : ℝ) (h₀ : 0 < b) (h₁ : (7 : ℝ) ^ (x + 7) = 8 ^ x)
  (h₂ : x = Real.logb b (7 ^ 7)) : b = 8 / 7 := by

  simp_all [Real.rpow_def_of_pos, logb]
  rcases eq_or_ne (Real.log b) 0 with h₃ | h₃
  repeat' specialize h₁; field_simp [h₃] at h₁
  rw [← Real.exp_log h₀, ← Real.exp_log (show (0 : ℝ) < 8 / 7 by norm_num)]
  field_simp [Real.log_div] at * <;> nlinarith [Real.log_pos (show (1 : ℝ) < 7 by norm_num),
    Real.log_lt_log (by positivity) (show (7 : ℝ) < 8 by norm_num)]