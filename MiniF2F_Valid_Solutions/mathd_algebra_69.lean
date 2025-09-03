import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_69 (rows seats : ℕ) (h₀ : rows * seats = 450)
  (h₁ : (rows + 5) * (seats - 3) = 450) : rows = 25 := by

  classical
    have hᵢ : seats ≠ 0 := fun h => by simp [h] at h₀
    have hᵣ : 0 < rows := by nlinarith [h₀, h₁, hᵢ]
    have hₛ: seats ≤ 450 := by nlinarith
    interval_cases seats <;> (try omega)
    done