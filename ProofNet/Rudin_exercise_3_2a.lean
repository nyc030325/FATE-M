import Mathlib

open Topology Filter Real Complex TopologicalSpace Finset
open scoped BigOperators
noncomputable section

theorem Rudin_exercise_3_2a
  : Tendsto (λ (n : ℝ) => (sqrt (n^2 + n) - n)) atTop (𝓝 (1/2)) := by

  rw [Metric.tendsto_atTop] <;> aesop
  refine ⟨max (2 : ℝ) (4 / ε), fun n hn => ?_⟩
  field_simp [Real.dist_eq, abs_eq_max_neg]
  aesop (add simp [max_le_iff])
  all_goals rw [div_le_iff (by positivity)] at right; nlinarith [Real.sqrt_nonneg (n ^ 2 + n), Real.sq_sqrt (by nlinarith : 0 ≤ n ^ 2 + n)]
