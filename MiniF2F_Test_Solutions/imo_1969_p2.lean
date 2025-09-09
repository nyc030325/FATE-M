import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem imo_1969_p2
  (m n : ℝ)
  (k : ℕ)
  (a : ℕ → ℝ)
  (y : ℝ → ℝ)
  (h₀ : 0 < k)
  (h₁ : ∀ x, y x = ∑ i in Finset.range k, ((Real.cos (a i + x)) / (2^i)))
  (h₂ : y m = 0)
  (h₃ : y n = 0) : ∃ t : ℤ, m - n = t * Real.pi := by

  have h_cos_add : ∀ i x, Real.cos (a i + x) = Real.cos (a i) * Real.cos x - Real.sin (a i) * Real.sin x
  simp [cos_add, add_right_inj]

  have h_y_sum_expanded : ∀ (x : ℝ), y x = ∑ i in (Finset.range k : Finset ℕ), (Real.cos (a i) * Real.cos x - Real.sin (a i) * Real.sin x) / ((2 : ℕ) ^ i : ℝ)
  simp [h₁, h_cos_add ]

  have h_y_sum_split : ∀ (x : ℝ), y x = (∑ i in (Finset.range k : Finset ℕ), Real.cos (a i) * Real.cos x / ((2 : ℕ) ^ i : ℝ)) - (∑ i in (Finset.range k : Finset ℕ), Real.sin (a i) * Real.sin x / ((2 : ℕ) ^ i : ℝ))
  intro z <;> simp_rw [h_y_sum_expanded]
  simp [sub_div, Finset.sum_sub_distrib]

  have h_y_expand : ∀ (x : ℝ), y x = (∑ i in (Finset.range k : Finset ℕ), Real.cos (a i) / ((2 : ℕ) ^ i : ℝ)) * Real.cos x - (∑ i in (Finset.range k : Finset ℕ), Real.sin (a i) / ((2 : ℕ) ^ i : ℝ)) * Real.sin x
  intro x_exp
  simp only [Finset.sum_mul, h_y_sum_split]
  congr <;> symm <;> field_simp <;> ring

  have h_k_ge_one : 1 ≤ k
  apply Nat.succ_le_of_lt    <;> exact h₀

  have h_complex_repr : (⟨∑ i in (Finset.range k : Finset ℕ), Real.cos (a i) / ((2 : ℕ) ^ i : ℝ), ∑ i in (Finset.range k : Finset ℕ), Real.sin (a i) / ((2 : ℕ) ^ i : ℝ)⟩ : ℂ) = ∑ i in (Finset.range k : Finset ℕ), Complex.exp (↑(a i) * Complex.I) / ↑(((2 : ℕ) ^ i) : ℝ)
  simp [Complex.exp_mul_I, div_eq_inv_mul, Complex.ext_iff]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> field_simp <;> norm_cast
  constructor <;> apply Finset.sum_congr <;> aesop
  field_simp [_root_.pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num] <;> ring
  norm_num [mul_comm _ 2, pow_mul]
  rewrite [show (4 : ℝ) ^ x = (2 * 2 : ℝ) ^ x by ring, mul_pow]
    <;> field_simp
    <;> ring

  have h_sum_split : (∑ i in (Finset.range k : Finset ℕ), Complex.exp (↑(a i) * Complex.I) / ↑(((2 : ℕ) ^ i) : ℝ)) = Complex.exp (↑(a 0) * Complex.I) + ∑ i in (Finset.Icc 1 (k-1) : Finset ℕ), Complex.exp (↑(a i) * Complex.I) / ↑(((2 : ℕ) ^ i) : ℝ)
  have h_range_split  : Finset.range k = insert 0 (Finset.Icc 1 (k - 1))
  ext x  <;>  simp  [Nat.lt_succ_iff]
  rcases x with (_|_|x) <;> omega
  rw [h_range_split, Finset.sum_insert]
  norm_num [pow_zero, eq_self_iff_true]
  simp [Nat.le_zero]

  have h_abs_head : Complex.abs (Complex.exp (↑(a 0) * Complex.I)) = 1
  simp [Complex.abs_exp, eq_self_iff_true]

  have h_tail_geom_sum_val : (∑ i in (Finset.Icc 1 (k - 1) : Finset ℕ), 1 / ((2 : ℕ) ^ i : ℝ)) = 1 - 1 / (2 : ℝ) ^ (k - 1)
  have h_tight  : (1 : ℝ) ≤ k
  norm_cast at * <;>
  linarith
  clear h_tight h_sum_split h_complex_repr h_y_expand h_y_sum_split h_y_sum_expanded h_cos_add h₂ h₃ h₁ h₀
  induction' k <;> simp [Finset.sum_Icc_succ_top, *]
  induction' ‹ℕ› <;> simp_all [Finset.sum_Icc_succ_top, pow_succ]
  ring
  <;>ring_nf

  have h_abs_tail_le : Complex.abs (∑ i in (Finset.Icc 1 (k-1) : Finset ℕ), Complex.exp (↑(a i) * Complex.I) / ↑(((2 : ℕ) ^ i) : ℝ)) ≤ 1 - 1 / (2 : ℝ) ^ (k - 1)
  rw [← h_tail_geom_sum_val]
  apply (Complex.abs.sum_le _ _).trans_eq
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.abs_exp_ofReal_mul_I, Nat.cast_pow, Nat.cast_ofNat]

  have h_abs_tail_lt_one : Complex.abs (∑ i in (Finset.Icc 1 (k-1) : Finset ℕ), Complex.exp (↑(a i) * Complex.I) / ↑(((2 : ℕ) ^ i) : ℝ)) < 1
  refine lt_of_le_of_lt h_abs_tail_le ?_
  refine sub_lt_self _ (by positivity)

  have h_abs_ge_by_rev_triangle : Complex.abs (∑ i in (Finset.range k : Finset ℕ), Complex.exp (↑(a i) * Complex.I) / ↑(((2 : ℕ) ^ i) : ℝ)) ≥ 1 - Complex.abs (∑ i in (Finset.Icc 1 (k-1) : Finset ℕ), Complex.exp (↑(a i) * Complex.I) / ↑(((2 : ℕ) ^ i) : ℝ))
  rw [h_sum_split]
  rw [← h_abs_head]
  apply Complex.abs.le_add

  have h_abs_ge_final : Complex.abs (∑ i in (Finset.range k : Finset ℕ), Complex.exp (↑(a i) * Complex.I) / ↑(((2 : ℕ) ^ i) : ℝ)) ≥ 1 / (2 : ℝ) ^ (k-1)
  refine' _root_.trans h_abs_ge_by_rev_triangle _
  linarith [h_abs_tail_le]

  have h_abs_gt_zero : 0 < Complex.abs (∑ i in (Finset.range k : Finset ℕ), Complex.exp (↑(a i) * Complex.I) / ↑(((2 : ℕ) ^ i) : ℝ))
  linarith [pow_two_nonneg ((k - 1 : ℕ) : ℝ) ]

  have h_complex_val_ne_zero : (⟨∑ i in (Finset.range k : Finset ℕ), Real.cos (a i) / ((2 : ℕ) ^ i : ℝ), ∑ i in (Finset.range k : Finset ℕ), Real.sin (a i) / ((2 : ℕ) ^ i : ℝ)⟩ : ℂ) ≠ 0
  focus all_goals (norm_num; aesop)

  have h_coeffs_polar : ∃ (R b : ℝ), 0 < R ∧ (∑ i in (Finset.range k : Finset ℕ), Real.cos (a i) / ((2 : ℕ) ^ i : ℝ)) = R * Real.cos b ∧ (∑ i in (Finset.range k : Finset ℕ), Real.sin (a i) / ((2 : ℕ) ^ i : ℝ)) = R * Real.sin b
  set x := ∑ i ∈ Finset.range k, cos (a i) / ((2 : ℝ) ^ i)
  use Complex.abs (∑ i ∈ Finset.range k, Complex.exp (↑(a i) * Complex.I) / ↑(↑2 ^ i))
  let y : ℝ := ∑ i ∈ Finset.range k, sin (a i) / 2^i
  have h := Complex.abs_mul_cos_add_sin_mul_I (∑ i in Finset.range k, Complex.exp ((a i : ℝ) * Complex.I) / (2 : ℂ) ^ i)
  use  Complex.arg (∑ i in Finset.range k, Complex.exp (↑(a i) * Complex.I) / (2:ℝ) ^ i)
  simp_all [Complex.ext_iff]

  have h_y_rewritten_with_polar : ∃ (R a : ℝ), 0 < R ∧ ∀ x, y x = R * Real.cos a * Real.cos x - R * Real.sin a * Real.sin x
  obtain ⟨R, phi, hR_pos, h_cos_eq1, h_sin_eq1⟩ :=  h_coeffs_polar
  use R, phi <;> simp_all[Complex.exp_mul_I, Complex.abs]

  have h_y_collapsed_to_single_cos : ∃ (R  a : ℝ), 0 < R ∧ ∀ x, y x = R * Real.cos (x + a)
  rcases h_y_rewritten_with_polar with ⟨R, a', h_R_pos, h_y_⟩
  use R, a', h_R_pos <;> intros <;> simp [h_y_, cos_add] <;> ring

  have h_y_is_sinusoid : ∃ (R a : ℝ), 0 < R ∧ (∀ x, y x = R * Real.cos (x - a))
  obtain ⟨ R, a, _, hy  ⟩ := h_y_collapsed_to_single_cos
  use R, -a <;> aesop

  have h_roots_exist : ∃ (R a : ℝ), 0 < R ∧ y m = R * Real.cos (m - a) ∧ y n = R * Real.cos (n - a)
  rcases h_y_is_sinusoid with ⟨R, a, h_R_pos, h_y_R_a⟩
  exact ⟨ R, a, h_R_pos,
    by simp [h_y_R_a], by simp [h_y_R_a] ⟩

  have h_cos_zero : ∃ (R a : ℝ), 0 < R ∧ Real.cos (m - a) = 0 ∧ Real.cos (n - a) = 0
  rcases h_roots_exist with ⟨R, a, h_rPos,  h_mEq,  h_nEq⟩
  exact
    ⟨R, a, h_rPos,
      by have := h₂; have := h₃; field_simp [h₁] at * <;> nlinarith,
      by have := h₃; have := h₂; field_simp [h₁] at * <;> nlinarith⟩

  have h_roots_in_pi_half_multiples : ∃ (a : ℝ) (t₁ t₂ : ℤ), m - a = (2 * (t₁ : ℝ) + 1) * Real.pi / 2 ∧ n - a = (2 * (t₂ : ℝ) + 1) * Real.pi / 2
  rcases h_cos_zero with ⟨R, a, _, h_m_cos_zero, h_n_cos_zero⟩
  rw [ cos_eq_zero_iff] at h_m_cos_zero  h_n_cos_zero
  exact ⟨ a,  ↑( Classical.choose h_m_cos_zero ) , ↑( Classical.choose h_n_cos_zero ) , by convert h_m_cos_zero.choose_spec , by convert  h_n_cos_zero.choose_spec ⟩

  have h_m_minus_n_form : ∃ t₁ t₂ : ℤ, m - n = ((2 * (t₁ : ℝ) + 1) * Real.pi / 2) - ((2 * (t₂ : ℝ) + 1) * Real.pi / 2)
  obtain ⟨z, t₁, t₂, h_z_root_m, h_z_root_n⟩ := h_roots_in_pi_half_multiples
  refine ⟨t₁ , t₂,?_⟩<;>
  linarith

  have h_m_minus_n_simplified : ∃ t₁ t₂ : ℤ, m - n = (↑(t₁ - t₂) : ℝ) * Real.pi
  rcases h_m_minus_n_form with ⟨t₁, t₂, h_form⟩  <;>
    exists t₁  <;> exists t₂  <;>  field_simp at h_form ⊢  <;>  linarith

  obtain ⟨t₁, t₂,h_m_sub_n_t₁_t₂⟩ := h_m_minus_n_simplified  <;>  use t₁ - t₂  <;>  linarith [h_m_sub_n_t₁_t₂]
