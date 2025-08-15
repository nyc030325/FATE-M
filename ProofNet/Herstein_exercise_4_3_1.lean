import Mathlib

open Fintype Set Real Ideal Polynomial
open scoped BigOperators
noncomputable section

theorem Herstein_exercise_4_3_1 {R : Type*} [CommRing R] (a : R) :
  ∃ I : Ideal R, {x : R | x*a=0} = I := by

  use (Submodule.span R ({ a } : Set R)).annihilator
  ext x
  simp only [SetLike.mem_coe, Submodule.mem_annihilator_span_singleton, Set.mem_setOf_eq]
  simp only [Algebra.id.smul_eq_mul, mul_comm]
