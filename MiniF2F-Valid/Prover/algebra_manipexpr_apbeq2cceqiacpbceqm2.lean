import Mathlib
open BigOperators Real Nat Topology

theorem algebra_manipexpr_apbeq2cceqiacpbceqm2 (a b c : ℂ) (h₀ : a + b = 2 * c)
  (h₁ : c = Complex.I) : a * c + b * c = -2 := by

  try simp_all [Complex.ext_iff]
  first | nlinarith | rw [← sub_eq_iff_eq_add]