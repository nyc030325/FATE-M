import Mathlib

open Topology Filter Real Complex TopologicalSpace Finset
open scoped BigOperators
noncomputable section

theorem Rudin_exercise_4_1a
  : ∃ (f : ℝ → ℝ), (∀ (x : ℝ), Tendsto (λ y => f (x + y) - f (x - y)) (𝓝 0) (𝓝 0)) ∧ ¬ Continuous f := by

  refine ⟨fun x => if x = 0 then 0 else 1, ?_, ?_⟩
  intro a
  by_cases ha : a = 0
  any_goals aesop (add simp Continuous)
  rw [Metric.tendsto_nhds_nhds]
  any_goals contrapose a
  all_goals simp [Metric.continuous_iff]
  intro ε hε
  exists min (|a| / 2) (ε / 2)
  constructor <;> aesop
  any_goals use 0; aesop
  all_goals try cases abs_cases a <;> cases abs_cases x <;> linarith
  exact ⟨1,by norm_num, fun x hx => ⟨-(x / 2), by apply abs_lt.2; constructor <;> linarith, by aesop⟩⟩
