import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_37 (x y : ℝ) (h₀ : x + y = 7) (h₁ : 3 * x + y = 45) : x ^ 2 - y ^ 2 = 217 := by

  nlinarith [ (show x = 19 by linarith), show y = -12 by linarith ]