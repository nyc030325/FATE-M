import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_32 (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ n ∣ 36) : (∑ k in S, k) = 91 := by

  exact eq_comm.1
      (by
        have : S = Finset.filter (λ k => k ∣ 36) (Finset.range 37) := by
          ext n
          simp [h₀]
        rw [this]; norm_cast)