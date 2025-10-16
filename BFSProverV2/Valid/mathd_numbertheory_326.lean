import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_326 (n : ℤ) (h₀ : (n - 1) * n * (n + 1) = 720 ) : n + 1 = 10 := by

  any_goals
     nlinarith [sq_nonneg (n^2 - 1)]