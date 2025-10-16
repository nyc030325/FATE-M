import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_221 (S : Finset ℕ)
  (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S.card = 11 := by

  classical
  have : S = Finset.filter (fun n : ℕ => 0 < n ∧ n < 1000 ∧ n.divisors.card = 3) (Finset.Ico 1 1000)
    := by aesop
  rw [this]
  symm
  native_decide