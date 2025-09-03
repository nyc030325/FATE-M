import Mathlib
open BigOperators Real Nat Topology

theorem numbertheory_nckeqnm1ckpnm1ckm1 (n k : ℕ) (h₀ : 0 < n ∧ 0 < k) (h₁ : k ≤ n) :
  Nat.choose n k = Nat.choose (n - 1) k + Nat.choose (n - 1) (k - 1) := by

  rcases n with (_ | _ | n) <;>
     rcases k with (_ | _ | k) <;>
     simp_all_arith [Nat.choose]