import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem amc12a_2019_p9 (a : ℕ → ℚ) (h₀ : a 1 = 1) (h₁ : a 2 = 3 / 7)
  (h₂ : ∀ n, a (n + 2) = a n * a (n + 1) / (2 * a n - a (n + 1))) :
  ↑(a 2019).den + (a 2019).num = 8078 := by

  have an_formula : ∀ n ≥ 1, a n = 3 / (4 * (n : ℚ) - 1) := by
    intro n base
    induction' n using Nat.twoStepInduction with step
    case _ => norm_num at * <;> norm_cast
    norm_num [h₀, mul_comm (2 : ℚ), sub_eq_zero]
    cases step <;>
    simp_all [Nat.succ_eq_add_one] <;> ring_nf
    field_simp <;>
    ring_nf <;> field_simp
      <;> ring_nf

  have a_2019_value : a 2019 = (3 : ℚ) / 8075 := by
    all_goals field_simp [an_formula] <;>(
      ring
      done
    )

  have final_calculation : ↑(8075 : ℕ) + (3 : ℤ) = 8078 := by
    try norm_cast
    <;> omega

  simp_all
  <;> rfl
