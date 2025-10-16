import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem amc12a_2021_p22
  (a b c : ℝ)
  (f : ℝ → ℝ)
  (h₀ : ∀ x, f x = x^3 + a * x^2 + b * x + c)
  (h₁ : f⁻¹' {0} = {Real.cos (2 * Real.pi / 7), Real.cos (4 * Real.pi / 7), Real.cos (6 * Real.pi / 7)}) :
  a * b * c = 1 / 32 := by

  have h_roots_are_distinct : Real.cos (2 * Real.pi / 7) ≠ Real.cos (4 * Real.pi / 7) ∧ Real.cos (2 * Real.pi / 7) ≠ Real.cos (6 * Real.pi / 7) ∧ Real.cos (4 * Real.pi / 7) ≠ Real.cos (6 * Real.pi / 7)
  set α := (2 * Real.pi / 7 : ℝ)
  set_option tactic.skipAssignedInstances false in
  simp [α]
  refine' ⟨_, _, _⟩ <;> refine ne_of_gt <|
    Real.cos_lt_cos_of_nonneg_of_le_pi ?_ ?_ ?_ <;> linarith [pi_pos, pi_nonneg]

  have h_a_vieta : a = -(Real.cos (2 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) + Real.cos (6 * Real.pi / 7))
  have H := h₁
  have hf := funext h₀
  aesop (add simp [Set.ext_iff])
  have h₁ := H (cos (2 * Real.pi / 7))
  have h₂ := H (cos (4 * Real.pi / 7))
  have h₃ := H (cos (6 * Real.pi / 7))
  on_goal 1 => field_simp [← sub_eq_zero] at h₁ h₂ h₃
  norm_num at * <;> ring
  field_simp [← sub_eq_zero] at h₁ h₂ h₃
  field_simp [← sub_eq_zero, ← mul_eq_mul_left_iff] at *
  norm_num [mul_div_assoc] at *
  ring_nf at *
  erw [add_eq_zero_iff_eq_neg]
  let x := cos (Real.pi * (6 / 7))
  replace h₃ := eq_neg_of_add_eq_zero_right h₃
  replace h₁ := H (cos (Real.pi * (2 / 7)))
  specialize H 1 <;> simp_all
  field_simp [← sub_eq_zero] at *
  ring_nf at *
  replace h₃ := eq_neg_of_add_eq_zero_right h₃
  try apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero_of_ne left) (sub_ne_zero_of_ne right))
  nlinarith [mul_self_pos.2 (sub_ne_zero_of_ne left), mul_self_pos.2 (sub_ne_zero_of_ne left_1),
      mul_self_pos.2 (sub_ne_zero_of_ne right), cos_pi, cos_pi_div_two]

  have h_b_vieta : b = Real.cos (2 * Real.pi / 7) * Real.cos (4 * Real.pi / 7) + Real.cos (2 * Real.pi / 7) * Real.cos (6 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) * Real.cos (6 * Real.pi / 7)
  rw [ eq_comm]
  have h₀'' (x : ℝ) : f x = x ^ 3 + a * x ^ 2 + b * x + c := h₀ x
  simp_all [h₀, h₁, h_a_vieta]
  replace h₁ := h₁.symm
  simp_all [Set.ext_iff, Set.mem_preimage, Set.mem_singleton_iff]
  have hf := h₁ (cos (2 * Real.pi / 7))
  have h₂ := h₁ (cos (4 * Real.pi / 7)) <;> have h₃ := h₁ (cos (6 * Real.pi / 7)) <;> aesop
  rw [← sub_eq_zero] at hf h₂ h₃
  apply mul_left_cancel₀ (sub_ne_zero_of_ne right) <;> apply mul_left_cancel₀ (sub_ne_zero_of_ne left_1) <;> apply mul_left_cancel₀ (sub_ne_zero_of_ne left) <;> nlinarith [cos_sq_add_sin_sq (2 * Real.pi / 7), cos_sq_add_sin_sq (4 * Real.pi / 7), cos_sq_add_sin_sq (6 * Real.pi / 7)] <;> ring

  have h_c_vieta : c = -(Real.cos (2 * Real.pi / 7) * Real.cos (4 * Real.pi / 7) * Real.cos (6 * Real.pi / 7))
  set α := 2 * Real.pi / 7
  erw [Set.ext_iff] at h₁
  have h_c := h₀ 0
  simp [h₀] at h_a_vieta h_b_vieta h_c
  have hf := funext h₀
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at h₁
  have hf1 := h₁ (cos α)
  have hf2 := h₁ (cos (4 * Real.pi / 7))
  have  hf3  := h₁ (cos (6 * Real.pi / 7))
  simp_all [Set.mem_insert, Set.mem_singleton]
  have h₂ := h₁ (cos α)
  simp [← sub_eq_zero] at h₂
  ring_nf at * <;> try nlinarith

  have h_cos_symmetry_1 : Real.cos (12 * Real.pi / 7) = Real.cos (2 * Real.pi / 7)
  nth_rw 1 [← Real.cos_sub_two_pi] <;> ring
  simp [neg_div, cos_pi]

  have h_cos_symmetry_2 : Real.cos (10 * Real.pi / 7) = Real.cos (4 * Real.pi / 7)
  rw [show (10 * Real.pi / 7 : ℝ) = 2 * Real.pi - (4 * Real.pi / 7) by
                  ring,
      Real.cos_sub] <;> try simp [h_cos_symmetry_1]

  have h_cos_symmetry_3 : Real.cos (8 * Real.pi / 7) = Real.cos (6 * Real.pi / 7)
  rw [← Real.cos_sub_two_pi] <;>.ring_nf <;>.norm_num

  have hz_ne_one : Complex.exp (2 * Real.pi * Complex.I / 7) ≠ 1
  on_goal 1 => simp [Complex.ext_iff]
  intro hExpRe <;> simp_all [Complex.exp_re, Complex.exp_im]
  apply (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by
    linarith [pi_pos])).ne'

  have hz_pow_7_eq_one : (Complex.exp (2 * Real.pi * Complex.I / 7)) ^ 7 = 1
  rw [← Complex.exp_nat_mul, mul_comm] <;> try simp

  have h_geom_sum_formula : (∑ k in (Finset.range 7 : Finset ℕ), (Complex.exp (2 * Real.pi * Complex.I / 7)) ^ k) = ((Complex.exp (2 * Real.pi * Complex.I / 7)) ^ 7 - 1) / (Complex.exp (2 * Real.pi * Complex.I / 7) - 1)
  rw  [geom_sum_eq hz_ne_one]

  have h_geom_sum_roots_of_unity : (∑ k in (Finset.range 7 : Finset ℕ), (Complex.exp (2 * Real.pi * Complex.I / 7)) ^ k) = 0
  simp [h_geom_sum_formula , hz_pow_7_eq_one]

  have h_sum_re_zero : Complex.re (∑ k in (Finset.range 7 : Finset ℕ), (Complex.exp (2 * Real.pi * Complex.I / 7)) ^ k) = 0
  simp_all [Complex.ext_iff]

  have h_sum_re_is_sum_re : Complex.re (∑ k in (Finset.range 7 : Finset ℕ), (Complex.exp (2 * Real.pi * Complex.I / 7)) ^ k) = (∑ k in (Finset.range 7 : Finset ℕ), Complex.re ((Complex.exp (2 * Real.pi * Complex.I / 7)) ^ k))
  simp [Finset.sum_range_succ]

  have h_re_pow_is_cos : ∀ k : ℕ, Complex.re ((Complex.exp (2 * Real.pi * Complex.I / 7)) ^ k) = Real.cos (k * (2 * Real.pi / 7))
  intro k
  rw [←Complex.exp_nat_mul, Complex.exp_re]
  simp [ Complex.exp_re, Complex.exp_im ]

  have h_sum_cos_roots_of_unity : (∑ k in (Finset.range 7 : Finset ℕ), Real.cos (k * (2 * Real.pi / 7))) = 0
  simp_rw [h_re_pow_is_cos] at h_sum_re_is_sum_re
  simp_all

  have h_sum_cos_expanded : Real.cos 0 + Real.cos (2 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) + Real.cos (6 * Real.pi / 7) + Real.cos (8 * Real.pi / 7) + Real.cos (10 * Real.pi / 7) + Real.cos (12 * Real.pi / 7) = 0
  convert h_sum_cos_roots_of_unity using 1
  simp [Finset.sum_range_succ]
  ring_nf

  have h_sum_cos_simplified : (1 : ℝ) + 2 * (Real.cos (2 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) + Real.cos (6 * Real.pi / 7)) = 0
  simp_all [h_cos_symmetry_1, h_cos_symmetry_2, h_cos_symmetry_3 ]
  try linarith

  have h_sum_roots_value : Real.cos (2 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) + Real.cos (6 * Real.pi / 7) = -(1 : ℝ) / 2
  (
      linarith)

  have h_prod_sum_relation_1 : 2 * (Real.cos (2 * Real.pi / 7) * Real.cos (4 * Real.pi / 7)) = Real.cos (6 * Real.pi / 7) + Real.cos (2 * Real.pi / 7)
  have h_cos_add_cos : cos (6 * Real.pi / 7) + cos (2 * Real.pi / 7) = 2 * cos ((6 * Real.pi / 7 + 2 * Real.pi / 7) / 2) * cos ((6 * Real.pi / 7 - 2 * Real.pi / 7) / 2)
  rw[cos_add_cos]
  on_goal 1 => rw [h_cos_add_cos]
  ring_nf

  have h_prod_sum_relation_2 : 2 * (Real.cos (2 * Real.pi / 7) * Real.cos (6 * Real.pi / 7)) = Real.cos (8 * Real.pi / 7) + Real.cos (4 * Real.pi / 7)
  rw [cos_add_cos, ← sub_eq_zero]
  on_goal 1 => ring

  have h_prod_sum_relation_3 : 2 * (Real.cos (4 * Real.pi / 7) * Real.cos (6 * Real.pi / 7)) = Real.cos (10 * Real.pi / 7) + Real.cos (2 * Real.pi / 7)
  try have := Real.cos_add (4 * Real.pi / 7) (6 * Real.pi / 7); ring
  ring_nf at this ⊢ <;> simp_all [show 10 / 7 = 1 + 3 / 7 by norm_num, cos_add]
  have: Real.pi * (2/7 : ℝ) = Real.pi * (6/7 : ℝ) - Real.pi * (4/7 : ℝ) := by ring
  norm_num [this, cos_sub ]
  ring <;>
  simp <;> ring

  have h_sum_prods_eq_sum_roots : 2 * (Real.cos (2 * Real.pi / 7) * Real.cos (4 * Real.pi / 7) + Real.cos (2 * Real.pi / 7) * Real.cos (6 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) * Real.cos (6 * Real.pi / 7)) = 2 * (Real.cos (2 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) + Real.cos (6 * Real.pi / 7))
  linarith [h_prod_sum_relation_1, h_prod_sum_relation_2, h_prod_sum_relation_3, h_cos_symmetry_1,symm (h_cos_symmetry_1),
    h_cos_symmetry_2,symm (h_cos_symmetry_2), h_cos_symmetry_3, symm h_cos_symmetry_3]
    <;> linarith [@Real.pi_pos]

  have h_sum_prods_value : Real.cos (2 * Real.pi / 7) * Real.cos (4 * Real.pi / 7) + Real.cos (2 * Real.pi / 7) * Real.cos (6 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) * Real.cos (6 * Real.pi / 7) = -(1 : ℝ) / 2
  linarith[Real.pi_gt_three]

  have h_root_3_alt_rep : Real.cos (6 * Real.pi / 7) = Real.cos (8 * Real.pi / 7)
  rw [h_cos_symmetry_3]

  have h_prod_cos_identity : Real.cos (2 * Real.pi / 7) * Real.cos (4 * Real.pi / 7) * Real.cos (8 * Real.pi / 7) = (1 : ℝ) / 8
  field_simp [h_root_3_alt_rep, h_sum_roots_value, h_sum_prods_value] at *
  nlinarith [_root_.sq_nonneg (cos (2 * Real.pi / 7) - cos (4 * Real.pi / 7)),
    _root_.sq_nonneg (cos (4 * Real.pi / 7)), cos_sq_le_one (8 * Real.pi / 7)]

  have h_prod_roots_value : Real.cos (2 * Real.pi / 7) * Real.cos (4 * Real.pi / 7) * Real.cos (6 * Real.pi / 7) = (1 : ℝ) / 8
  rw [←h_root_3_alt_rep] at h_prod_cos_identity
  exact h_prod_cos_identity

  have h_a_value : a = (1 : ℝ) / 2
  simp [h_a_vieta, h_sum_roots_value]
  ring

  have h_b_value : b = -(1 : ℝ) / 2
  rw [h_b_vieta,h_sum_prods_value]

  have h_c_value : c = -((1 : ℝ) / 8)
  rw [h_c_vieta, neg_eq_iff_eq_neg] <;>
  linarith[Real.pi_pos]

  have h_abc_product : a * b * c = ((1 : ℝ) / 2) * (-(1 : ℝ) / 2) * (-((1 : ℝ) / 8))
  norm_num [h_a_value, h_b_value, h_c_value]

  rw [h_abc_product] <;> ring_nf
