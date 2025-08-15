import Mathlib

open Fintype Complex Polynomial LinearMap FiniteDimensional Module Module.End
open scoped BigOperators InnerProductSpace

theorem Axler_exercise_1_7 : ∃ U : Set (ℝ × ℝ),
  (U ≠ ∅) ∧
  (∀ (c : ℝ) (u : ℝ × ℝ), u ∈ U → c • u ∈ U) ∧
  (∀ U' : Submodule ℝ (ℝ × ℝ), U ≠ ↑U') := by

  use ({(x, y) : ℝ × ℝ | ∃ c : ℝ, y = c * x} : Set (ℝ × ℝ))
  constructor
  intro h
  rw [Set.ext_iff] at h
  all_goals simp at *
  simp [mul_comm, mul_assoc, mul_left_comm]
  refine' ⟨fun c a b => _, _⟩
  rcases em (a = 0) with h | h <;> rcases em (c = 0) with h' | h' <;> tauto
  intro W' hW'
  have h1 : (1, 1) ∈ W'
  apply Set.ext_iff.mp at hW'
  have help : (1, 1) ∈ {x : ℝ × ℝ | ∃ c : ℝ, x.snd = c * x.fst}
  use 1  <;> simp
  rw [Set.mem_setOf] at help
  rcases help with ⟨c, help⟩
  have  : c = 1
  all_goals aesop (add simp [Set.ext_iff])
  have := hW' 1 1
  all_goals have h2 := hW' 1 0
  all_goals
    simp at *
  all_goals have h3 := hW' 0 1
  all_goals simp [eq_comm] at * <;> tauto
  have h := hW' 0 1
  simp[h3] at h
  specialize hW' 0 1
  simp at hW' <;> aesop
  have h₃ : (0, 1) ∈ W'
  have h₃₁ : (1, 1) - (1, 0) = (0, 1)
  ext <;> simp
  convert  Submodule.sub_mem W'  h1 h2 using 1
  all_goals (try aesop)
