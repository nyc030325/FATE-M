import Mathlib

open Fintype Complex Polynomial LinearMap FiniteDimensional Module Module.End
open scoped BigOperators InnerProductSpace

theorem Axler_exercise_3_8 {F V W : Type*}  [AddCommGroup V]
  [AddCommGroup W] [Field F] [Module F V] [Module F W]
  (L : V →ₗ[F] W) :
  ∃ U : Submodule F V, U ⊓ (ker L) = ⊥ ∧
  (range L = range (domRestrict L U)):= by

  rcases exists_isCompl (ker L) with ⟨C, hC₁, hC₂⟩
  refine ⟨C, ?_, ?_⟩
  · rw [inf_comm]; exact hC₁.eq_bot
  ext w
  constructor
  all_goals rintro ⟨v, rfl⟩
  rw [LinearMap.mem_range]
  have : v ∈ ker L ⊔ C
  aesop
  rw [Submodule.mem_sup] at this
  obtain ⟨y, hy, z, hz, rfl⟩ := this
  refine ⟨⟨z, hz⟩, ?_⟩
  rw [LinearMap.domRestrict_apply, L.map_add, hy, zero_add]
  exact ⟨v, rfl⟩
