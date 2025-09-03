import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_13 (u v : ℕ) (S : Set ℕ)
  (h₀ : ∀ n : ℕ, n ∈ S ↔ 0 < n ∧ 14 * n % 100 = 46) (h₁ : IsLeast S u)
  (h₂ : IsLeast (S \ {u}) v) : (u + v : ℚ) / 2 = 64 := by

  try simp [IsLeast, h₀, Set.mem_diff] at h₁ h₂
  have := h₁.2
  have := h₂.1.1
  aesop (add simp lowerBounds)
  obtain h₄ | h₄ := le_or_gt u 64
  repeat interval_cases hu : u <;> try omega
  any_goals specialize right_1 <;> try omega
  all_goals specialize right_1 ?_ ?_ ?_
  any_goals tauto
  all_goals ring_nf at *
  all_goals  norm_num  at *
  all_goals field_simp ; norm_cast
  any_goals revert right; aesop
  any_goals apply Eq.symm
  all_goals
    specialize @right 39
    simp_all
  any_goals interval_cases u <;> try omega
  revert right_1_1
  aesop (add simp [Nat.mul_comm])
  case h =>
    have temp := right_1_1 (by omega : 0 < 89) (by omega)
      (by omega : 89 ≠ 39)
    repeat omega