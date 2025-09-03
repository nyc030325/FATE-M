import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2008_p4 : (∏ k in Finset.Icc (1 : ℕ) 501, ((4 : ℝ) * k + 4) / (4 * k)) = 502 := by

  rw [← Rat.cast_ofNat] <;> norm_cast