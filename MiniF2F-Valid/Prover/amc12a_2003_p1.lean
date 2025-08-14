import Mathlib
open BigOperators Real Nat Topology

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

theorem amc12a_2003_p1 (u v : ℕ → ℕ) (h₀ : ∀ n, u n = 2 * n + 2) (h₁ : ∀ n, v n = 2 * n + 1) :
    ((∑ k in Finset.range 2003, u k) - ∑ k in Finset.range 2003, v k) = 2003 := by

  simp (config := {decide := Bool.true}) [h₀, h₁, mul_add, Finset.sum_add_distrib, Nat.add_comm]
