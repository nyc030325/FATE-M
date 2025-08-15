import Mathlib

open Function Fintype Subgroup Ideal Polynomial Submodule Zsqrtd
open scoped BigOperators
noncomputable section

theorem Artin_exercise_11_4_6a {F : Type*} [Field F] [Fintype F] (hF : card F = 7) :
  Irreducible (X ^ 2 + 1 : Polynomial F) := by

  have h₁ : ¬ IsSquare (-1 : F)
  simp [FiniteField.isSquare_neg_one_iff, hF]
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three]
  refine Multiset.eq_zero_iff_forall_not_mem.2 ?_
  intro a ha
  rw [mem_roots ?_] at ha
  rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at ha
  rw [add_eq_zero_iff_eq_neg] at ha
  refine h₁ ⟨a, ?_⟩
  rw [← ha, pow_two]
  exact ne_zero_of_mem_roots ha
  have : (X ^ 2 + 1 : F[X]).natDegree = 2
  compute_degree!
  rw [this]
  compute_degree!
