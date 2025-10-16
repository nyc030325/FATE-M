import Mathlib
open BigOperators Real Nat Topology

theorem imo_1974_p5 (a b c d s : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d)
  (h₁ : s = a / (a + b + d) + b / (a + b + c) + c / (b + c + d) + d / (a + c + d)) :
  1 < s ∧ s < 2 := by

  obtain ⟨ ha, hb, hc, hd⟩:= h₀
  simp [h₁, ← sub_pos]
  ring_nf at * <;> constructor <;> field_simp [h₁] at *
  all_goals (ring ; positivity)