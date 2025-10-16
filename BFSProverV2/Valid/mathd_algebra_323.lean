import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_323 (σ : Equiv ℝ ℝ) (h : ∀ x, σ.1 x = x ^ 3 - 8) : σ.2 (σ.1 (σ.2 19)) = 3 := by

  have h' := h (σ.invFun 19)
  norm_num [h'] at *
  nlinarith [sq_nonneg ((σ.symm 19) ^ 2), sq_nonneg ((σ.symm 19)) ]