import Mathlib
open BigOperators Real Nat Topology

theorem amc12b_2004_p3 (x y : ℕ) (h₀ : 2 ^ x * 3 ^ y = 1296) : x + y = 8 := by

  classical
    have : 0 < 2 ^ x * 3 ^ y := by positivity
    have A : 0 < 1296 := by norm_num
    rw [mul_comm] at h₀
    have B : 0 < 2 ^ x := pow_pos zero_lt_two _
    have C : 0 < 3 ^ y := pow_pos zero_lt_three _
    have D : 2 ^ x ≤ 1296 := by nlinarith [C]
    have Ex : x ≤ 11 := by
      rw [← @Nat.pow_le_pow_iff_right 2 x 11 (by norm_num1)]
      norm_cast
      linarith
    interval_cases x <;> (try omega)
  all_goals rw [mul_comm] at h₀; norm_cast at *; try omega
  all_goals
    rw [mul_comm] at h₀
    norm_cast  at h₀
    have : y < 12 := by  rw [← @Nat.pow_lt_pow_iff_right 3 y 12 (by norm_num1)]; norm_cast; omega
    interval_cases y <;> omega