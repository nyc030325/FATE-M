import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_234 (d : ℝ) (h₀ : 27 / 125 * d = 9 / 25) : 3 / 5 * d ^ 3 = 25 / 9 := by

  classical
    have : d = 5 / 3 := by linarith
    rw [this]; norm_num