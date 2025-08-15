import Mathlib

open Topology Filter Real Complex TopologicalSpace Finset
open scoped BigOperators
noncomputable section

theorem Rudin_exercise_5_3 {g : ℝ → ℝ} (hg : Continuous g)
  (hg' : ∃ M : ℝ, ∀ x : ℝ, |deriv g x| ≤ M) :
  ∃ N, ∀ ε > 0, ε < N → Function.Injective (λ x : ℝ => x + ε * g x) := by

  rcases hg' with ⟨C, hC⟩
  rcases em (C < 0) with hC_neg | hC_nonneg
  on_goal 1 => haveI := Classical.propDecidable
  any_goals use 0; aesop
  all_goals intro x y hxy
  all_goals nlinarith [hC (g (x * ε)) ]
