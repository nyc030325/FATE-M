import Mathlib
open BigOperators Real Nat Topology

theorem imo_1964_p1_1 (n : ℕ) (h₀ : 7 ∣ 2 ^ n - 1) : 3 ∣ n := by

  rw [← Nat.mod_add_div (2 ^ n) 7, ← Nat.mod_add_div n 3] at h₀
  have h:= Nat.mod_lt n (by decide : 0 < 3)
  interval_cases nth_rw: n % 3 <;> simp [pow_add, pow_mul, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod] at h₀ <;> omega