import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_405 (S : Finset ℕ) (h₀ : ∀ x, x ∈ S ↔ 0 < x ∧ x ^ 2 + 4 * x + 4 < 20) :
  S.card = 2 := by

  obtain rfl : S = Finset.filter (λ x => 0 < x ∧ x ^ 2 + 4 * x + 4 < 20) (Finset.range 4)
  exacts [by ext y; simpa [h₀] using by omega,
            by congr <;> aesop]