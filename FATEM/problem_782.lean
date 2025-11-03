import Mathlib


-- Define K as a field and U, V as finite-dimensional vector spaces over K
variable {K : Type} [Field K]
variable {U V : Type} [AddCommGroup U] [Module K U]
variable [AddCommGroup V] [Module K V]
variable [FiniteDimensional K U] [FiniteDimensional K V]

theorem problem_782 [FiniteDimensional K U]
    [FiniteDimensional K V] (h : Module.finrank K U = Module.finrank K V) {f : U →ₗ[K] V} :
    Function.Injective f ↔ Function.Surjective f := sorry
