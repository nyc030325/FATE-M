import Mathlib

open Fintype Set Real Ideal Polynomial
open scoped BigOperators
noncomputable section

theorem Herstein_exercise_2_1_18 {G : Type*} [Group G]
  [Fintype G] (hG2 : Even (card G)) :
  ∃ (a : G), a ≠ 1 ∧ a = a⁻¹ := by

  rw [even_iff_two_dvd] at hG2
  rcases exists_prime_orderOf_dvd_card 2 hG2 with ⟨a, ha⟩
  use a
  constructor
  rw [Ne, ← orderOf_eq_one_iff, ha]
  norm_num
  exact Eq.symm (inv_eq_self_of_orderOf_eq_two ha)
