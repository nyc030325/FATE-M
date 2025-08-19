import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_136 (n : ℕ) (h₀ : 123 * n + 17 = 39500) : n = 321 := by

  exact calc
     n = (39500 - 17) / 123 := by omega
    _  = 321      := by omega