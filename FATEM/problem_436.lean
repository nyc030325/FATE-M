import Mathlib

open ComplexConjugate

-- Prove that the set of complex numbers fixed by conjugation is the set of real numbers
theorem problem_436 : {z : ℂ | conj z = z} = {z : ℂ | ∃ (x : ℝ), z = x} := sorry
