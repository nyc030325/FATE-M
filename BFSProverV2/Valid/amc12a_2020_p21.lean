import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2020_p21 (S : Finset ℕ)
  (h₀ : ∀ n : ℕ, n ∈ S ↔ 5 ∣ n ∧ Nat.lcm 5! n = 5 * Nat.gcd 10! n) : S.card = 48 := by

  suffices S = Finset.filter (fun n : ℕ => 5 ∣ n ∧ 5!.lcm n = 5 * 10!.gcd n) (Finset.range (5 * 10! + 1)) by
    rw [this]; native_decide
  aesop (add simp factorial)
  aesop (add norm simp [Finset.ext_iff])
  have h := Nat.dvd_lcm_right 120 a
  contrapose h <;> simp_all
  rw [mul_comm]
  rw [Nat.dvd_mul]
  rw [ Nat.gcd_comm]
  rintro ⟨x, y, h₁, h₂, h⟩
  classical
    have : y ≤ 5 := Nat.le_of_dvd (by simp) h₂
    interval_cases y <;> aesop
  any_goals replace a_1 := Nat.dvd_gcd a_1 (by decide : 5 ∣ 3628800)
  any_goals  norm_num  at *
  all_goals  rw [Nat.gcd_comm] at *
  any_goals rw [Nat.dvd_gcd_iff] at h₁
  all_goals
     have h₂    := Nat.le_of_dvd (by norm_num : 0 < 3628800) h₁.1
     omega