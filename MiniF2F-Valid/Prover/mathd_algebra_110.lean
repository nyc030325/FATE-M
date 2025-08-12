import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_110 (q e : ℂ) (h₀ : q = 2 - 2 * Complex.I) (h₁ : e = 5 + 5 * Complex.I) :
    q * e = 20 := by

  rw [h₀, mul_comm] <;> simp [h₁, Complex.ext_iff] <;>
  ring