import Mathlib

theorem problem_7486 {R : Type*} [CommRing R] (a : R) {h₁ : ¬IsUnit a} : 
∃ (I : Ideal R), a ∈ I ∧ Ideal.IsMaximal I := sorry