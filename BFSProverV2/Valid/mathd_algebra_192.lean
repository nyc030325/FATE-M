import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_192 (q e d : ℂ) (h₀ : q = 11 - 5 * Complex.I) (h₁ : e = 11 + 5 * Complex.I)
    (h₂ : d = 2 * Complex.I) : q * e * d = 292 * Complex.I := by

  norm_num [Complex.ext_iff, h₀, h₁, h₂, ← mul_assoc]