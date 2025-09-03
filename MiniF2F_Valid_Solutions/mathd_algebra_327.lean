import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_327 (a : ℝ) (h₀ : 1 / 5 * abs (9 + 2 * a) < 1) : -7 < a ∧ a < -2 := by

  rcases _root_.abs_cases (9 + 2 * a) <;>
    constructor <;> { norm_num at h₀; linarith }