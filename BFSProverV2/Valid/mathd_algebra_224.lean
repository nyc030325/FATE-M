import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_224 (S : Finset ℕ)
  (h₀ : ∀ n : ℕ, n ∈ S ↔ Real.sqrt n < 7 / 2 ∧ 2 < Real.sqrt n) : S.card = 8 := by

  suffices S = {5, 6, 7, 8, 9, 10, 11, 12} by rw [this]; decide
  erw [Finset.ext_iff] <;> aesop
  any_goals norm_num[Real.sqrt_lt', Real.lt_sqrt] at *
  field_simp [lt_div_iff, mul_comm] at * <;> norm_cast at * <;>omega