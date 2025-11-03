import Mathlib

/-
Let $R$ be a finite commutative ring. Prove that any prime ideal $I$ of $R$ must be a maximal ideal.
-/
theorem problem_334 {R : Type*} [CommRing R] [Fintype R] (I : Ideal R) (hI : I.IsPrime) : I.IsMaximal := sorry
