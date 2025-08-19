import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem algebra_cubrtrp1oncubrtreq3_rcubp1onrcubeq5778
  (r : ℝ) (hr : r ≥ 0)
  (h₀ : r^(1 / 3: ℝ) + 1 / r^(1 / 3: ℝ) = 3) :
  r^3 + 1 / r^3 = 5778 := by

  have h₁ : (r^(1 / 3: ℝ) + 1 / r^(1 / 3: ℝ))^3 = 3^3 := by
    rw [h₀]

  have h₂ : (r^(1 / 3: ℝ))^3 + 1 / (r^(1 / 3: ℝ))^3 + 3 * (r^(1 / 3: ℝ) + 1 / r^(1 / 3: ℝ)) = 27 := by
    simp_all [pow_three, add_mul, add_comm, add_assoc, add_left_comm]
    have h0' := congr_arg (fun x => x * x) h₀
    simp only [mul_add, add_mul, add_pow] at h0'
    rcases eq_or_lt_of_le hr with (rfl | h_pos) <;> field_simp [*, pow_three] at *
    nlinarith [sq_nonneg (r ^ (1 / 3) * r ^ (1 / 3) - r ^ (1 / 3)),sq_nonneg (r ^ (1 / 3) * r ^ (1 / 3) - 2),sq_nonneg (r ^ (1 / 3) -1)]

  have h₃ : r + 1 / r + 3 * 3 = 27 := by
    simp_all [← Real.rpow_natCast]

  have h₄ : r + 1 / r = 18 := by
    nlinarith [h₀, h₁, h₂, h₃] <;> rify at *

  have h₅ : (r + 1 / r)^3 = 18^3 := by
    rw [pow_three] at* <;> norm_cast
    field_simp [h₄, pow_three]

  have h₆ : r^3 + 1 / r^3 + 3 * (r + 1 / r) = 5832 := by
    rw [pow_three] at h₅ <;> ring
    by_cases hr : r = 0 <;> field_simp [hr] at * <;> nlinarith

  have h₇ : r^3 + 1 / r^3 + 3 * 18 = 5832 := by
    nlinarith [h₃, h₂, h₁, h₀, h₆]

  have h₈ : r^3 + 1 / r^3 = 5778 := by
    linarith [(by positivity : 0 ≤ 3)]

  classical { exact_mod_cast h₈ }
