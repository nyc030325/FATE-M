import Mathlib
open BigOperators Real Nat Topology

theorem amc12_2000_p15 (f : ℂ → ℂ) (h₀ : ∀ x, f (x / 3) = x ^ 2 + x + 1)
  (h₁ : Fintype (f ⁻¹' {7})) : (∑ y in (f ⁻¹' {7}).toFinset, y / 3) = -1 / 9 := by

  replace h₀ : ∀ z, f z = (3 * z) ^ 2 + 3 * z + 1
  intro z₀
  convert h₀ (3 * z₀) using 0
  field_simp [mul_div_cancel_left₀]
  have hs : f ⁻¹' {7} = {2 / 3, -1}
  ext w <;> simp_all [Set.ext_iff]
  field_simp [← sub_eq_zero, ← mul_eq_mul_left_iff]
  ring_nf <;> aesop
  all_goals field_simp [Function.funext_iff] at *
  repeat' linear_combination a
  norm_num [hs,Finset.sum_insert, division_def]