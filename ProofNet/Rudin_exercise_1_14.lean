import Mathlib

open Topology Filter Real Complex TopologicalSpace Finset
open scoped BigOperators
noncomputable section

theorem Rudin_exercise_1_14
  (z : ℂ) (h : norm z = 1)
  : (norm (1 + z)) ^ 2 + (norm (1 - z)) ^ 2 = 4 := by

  field_simp [Complex.norm_eq_abs, Complex.abs_eq_sqrt_sq_add_sq] at *
  nlinarith
