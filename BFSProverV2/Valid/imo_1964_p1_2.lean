import Mathlib
open BigOperators Real Nat Topology

theorem imo_1964_p1_2 (n : ℕ) : ¬7 ∣ 2 ^ n + 1 := by

  rw [← Nat.mod_add_div n 3]
  have : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases rem_n : n % 3 <;> simp_all [pow_add, pow_mul, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]