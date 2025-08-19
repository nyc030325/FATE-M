import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_42 (S : Set ℕ) (u v : ℕ) (h₀ : ∀ a : ℕ, a ∈ S ↔ 0 < a ∧ 27 * a % 40 = 17)
    (h₁ : IsLeast S u) (h₂ : IsLeast (S \ {u}) v) : u + v = 62 := by

  have hu := h₀ u
  have vs := h₂
  classical aesop
  simp_rw [IsLeast, h₀] at h₁ vs
  aesop (add simp lowerBounds)
  revert right_1 right
  intro hy hy'
  rcases lt_or_le u 40 with hus | hus
  interval_cases hhu : u <;> try omega
  all_goals obtain hv | hv := le_or_lt v 40
  any_goals interval_cases hc : v <;> aesop
  pick_goal 3
  pick_goal 2
  any_goals first
  | omega
  | revert right_3 right_4 hy hy'
  any_goals (revert v; aesop)
  any_goals apply le_antisymm <;> try omega
  rotate_left
  any_goals nlinarith [hy' (by omega) (by omega : 27 * 11 % 40 = 17), hy' (by linarith) (by omega)]
    <;>omega
  contrapose!  right_2
  apply le_antisymm
  any_goals omega
  apply le_of_not_lt
  contrapose! hy
  exists (v - 40)
  valid