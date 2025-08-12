import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_33 (n : ℕ) (h₀ : n < 398) (h₁ : n * 7 % 398 = 1) : n = 57 := by

  interval_cases e : n <;>
           simp_all
         <;> omega