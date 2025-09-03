import Mathlib
open BigOperators Real Nat Topology

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

theorem amc12a_2017_p7 (f : ℕ → ℝ) (h₀ : f 1 = 2) (h₁ : ∀ n, 1 < n ∧ Even n → f n = f (n - 1) + 1)
  (h₂ : ∀ n, 1 < n ∧ Odd n → f n = f (n - 2) + 2) : f 2017 = 2018 := by

  have hm : (2017 : ℕ) = 2 * 1008 + 1 := by norm_num;
  norm_num (config := {decide := true}) [hm, h₀, h₁, h₂]
