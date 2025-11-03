import Mathlib

open Polynomial

theorem problem_367 {D : Type*} [CommRing D] [IsDomain D] (not_field : ¬ IsField D) : ¬ (IsPrincipalIdealRing D[X]) := sorry
