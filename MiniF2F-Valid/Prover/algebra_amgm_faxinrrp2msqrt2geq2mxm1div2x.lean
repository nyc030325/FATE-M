import Mathlib
open BigOperators Real Nat Topology

theorem algebra_amgm_faxinrrp2msqrt2geq2mxm1div2x :
  ∀ x > 0, 2 - Real.sqrt 2 ≥ 2 - x - 1 / (2 * x) := by

  refine' fun x h => _
  field_simp [abs_of_pos, h]
  rw [div_le_iff (by positivity)] <;> nlinarith [Real.sq_sqrt two_pos.le,
    sq_nonneg (x - (√2 / 2)), sq_nonneg (x - (1 / 2) * √2)]