import Mathlib
open BigOperators Real Nat Topology

theorem amc12a_2009_p2 : 1 + 1 / (1 + 1 / (1 + 1)) = (5 : ℚ) / 3 := by

  norm_num [-add_assoc] <;> field_simp <;> ring