import Mathlib

open Polynomial

theorem problem_7476 {R:Type*} [CommRing R] (f : R[X]) (_ : f ≠ 0) (exist_g : ∃ g : R[X], g ≠ 0 ∧ g * f = 0) : ∃ a : R, a ≠ 0 ∧ C a * f = 0 := sorry
