import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_451 (σ : Equiv ℝ ℝ) (h₀ : σ.2 (-15) = 0) (h₁ : σ.2 0 = 3) (h₂ : σ.2 3 = 9)
    (h₃ : σ.2 9 = 20) : σ.1 (σ.1 9) = 0 := by

  simp_all [Equiv.toFun_as_coe, Equiv.invFun_as_coe,
       eq_comm]