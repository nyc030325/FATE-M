import Mathlib

open Topology Filter Real Complex TopologicalSpace Finset
open scoped BigOperators
noncomputable section

theorem Rudin_exercise_5_1
  {f : ℝ → ℝ} (hf : ∀ x y : ℝ, |(f x - f y)| ≤ (x - y) ^ 2) :
  ∃ c, f = λ x => c := by

  use f 0
  have cont : ∀ x, HasDerivAt f 0 x
  intro a
  rw [hasDerivAt_iff_isLittleO]
  simp [Asymptotics.isLittleO_iff]
  intro ε ε_pos
  rw [Metric.eventually_nhds_iff]
  use ε / 1
  aesop (add simp [Real.dist_eq])
  have := hf y a
  refine le_trans this ?_
  cases abs_cases (y - a) <;> nlinarith [sq (ε - |y - a|), ε_pos]
  apply funext
  intro y
  obtain g := funext fun x => (cont x).deriv
  apply is_const_of_deriv_eq_zero
  exacts [fun x ↦ (cont x).differentiableAt, fun x ↦ by simp [g]]
