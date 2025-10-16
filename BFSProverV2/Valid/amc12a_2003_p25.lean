import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2003_p25 (a b : ℝ) (f : ℝ → ℝ) (h₀ : 0 < b)
  (h₁ : ∀ x, f x = Real.sqrt (a * x ^ 2 + b * x)) (h₂ : { x | 0 ≤ f x } = f '' { x | 0 ≤ f x }) :
  a = 0 ∨ a = -4 := by

  field_simp [Function.funext_iff, h₁] at h₂
  by_cases ha : a = 0 <;> simp_all [Real.sqrt_nonneg, Set.ext_iff]
  have hx := h₂ (-4)
  obtain ⟨w, hw⟩ := hx <;> try linarith [Real.sqrt_nonneg <| a * w ^ 2 + b * w]