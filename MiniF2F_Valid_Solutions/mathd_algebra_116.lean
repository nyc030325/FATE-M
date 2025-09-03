import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_116 (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4)
    (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : k = 19 / 4 := by

  case _ =>
    field_simp [h₀] at h₁
    nlinarith [Real.sq_sqrt (show 131 ≥ 0 by norm_num)]