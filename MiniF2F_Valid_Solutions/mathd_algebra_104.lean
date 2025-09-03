import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_104 (x : ℝ) (h₀ : 125 / 8 = x / 12) : x = 375 / 2 := by

  rcases eq_or_ne x 0 with hx_trivial | hx  <;> linarith