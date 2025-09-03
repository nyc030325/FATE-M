import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_35 (S : Finset ℕ)
  (h₀ : S = (Nat.sqrt 196).divisors) :
  (∑ k in S, k) = 24 := by

  simp [h₀, show (196 : ℕ) = 14 ^ 2 by norm_cast] at*
  rewrite [Nat.sqrt] <;> native_decide
