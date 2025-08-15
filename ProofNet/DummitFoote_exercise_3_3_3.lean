import Mathlib

open Fintype Subgroup Set Polynomial Ideal
open scoped BigOperators
noncomputable section

theorem DummitFoote_exercise_3_3_3 {p : Nat.Primes} {G : Type*} [Group G]
  {H : Subgroup G} [hH : H.Normal] (hH1 : H.index = p) :
  ∀ K : Subgroup G, K ≤ H ∨ H ⊔ K = ⊤ ∨ (K ⊓ H).relindex K = p := by

  intro K
  by_cases hKH : K ≤ H
  left
  exact hKH
  right
  apply Or.inl
  have : H < H ⊔ K
  apply Ne.lt_of_le
  intro h
  contrapose! hKH
  rw [h]
  exact le_sup_right
  exact le_sup_left
  have le_base : (H ⊔ K).index ∣ H.index
  exact Subgroup.index_dvd_of_le (le_sup_left : H ≤ H ⊔ K)
  erw [hH1] at le_base
  rw [Nat.dvd_prime p.prop] at le_base
  rw [@Subgroup.index_eq_one] at *
  rcases le_base with h1|h2
  exact h1
  refine index_eq_one.mp ?_
  absurd hKH
  refine Subgroup.relindex_eq_one.mp ?_
  refine mul_left_injective₀ (Nat.Prime.ne_zero p.2) ?_
  dsimp
  have:= Subgroup.relindex_mul_index (H := H) (K := H ⊔ K)
  simp_all
