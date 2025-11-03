import Mathlib

open Polynomial

theorem problem_3493 : ¬ IsField (ℚ[X] ⧸ Ideal.span {(X ^ 2 - 5 * X + 6 : ℚ[X])}) := sorry
