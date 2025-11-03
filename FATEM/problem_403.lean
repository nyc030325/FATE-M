import Mathlib

/-
Prove that in a Boolean ring, every prime ideal is a maximal ideal.
-/
theorem problem_403 {R : Type*} [BooleanRing R] {I : Ideal R} (hi : I.IsPrime) : I.IsMaximal := sorry