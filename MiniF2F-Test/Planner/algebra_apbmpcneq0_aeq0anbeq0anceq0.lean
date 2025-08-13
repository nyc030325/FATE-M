import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem algebra_apbmpcneq0_aeq0anbeq0anceq0
  (a b c : ℚ)
  (m n : ℝ)
  (h₀ : 0 < m ∧ 0 < n)
  (h₁ : m^3 = 2)
  (h₂ : n^3 = 4)
  (h₃ : (a:ℝ) + b * m + c * n = 0) :
  a = 0 ∧ b = 0 ∧ c = 0 := by

  have h_n_cubed_eq_m_sq_cubed : n^3 = (m^2)^3 := by
    nlinarith [pow_two_nonneg (n ^ 2), pow_two_nonneg (m ^ 3 - 2)]

  have h_n_eq_m_sq : n = m^2 := by
    aesop (add simp [pow_three])
    nlinarith [ sq_nonneg (m^2 - n), mul_pos (sq_pos_of_pos right) (mul_pos left left)]

  have h_poly_m : (a:ℝ) + (b:ℝ) * m + (c:ℝ) * m^2 = 0 := by
    simp_all

  have h_poly_m_mul_m : (a:ℝ) * m + (b:ℝ) * m^2 + (c:ℝ) * m^3 = 0 := by
    linear_combination (norm := (norm_num; ring)) h_poly_m * m

  have h_poly_m_mul_m_subst : (a:ℝ) * m + (b:ℝ) * m^2 + (c:ℝ) * (2:ℝ) = 0 := by
    simp_all

  have h_poly2 : (2:ℝ) * (c:ℝ) + (a:ℝ) * m + (b:ℝ) * m^2 = 0 := by
    linarith [h_poly_m_mul_m_subst,
    two_mul (c : ℝ), h₀.1]

  have h_elim_m_sq : (b:ℝ) * ((a:ℝ) + (b:ℝ) * m + (c:ℝ) * m^2) - (c:ℝ) * ((2:ℝ) * (c:ℝ) + (a:ℝ) * m + (b:ℝ) * m^2) = 0 := by
    simp [h_poly_m, h_poly2]
    <;> ring

  have h_key_relation_expanded : ((a:ℝ) * (b:ℝ) - (2:ℝ) * (c:ℝ) * (c:ℝ)) + ((b:ℝ) * (b:ℝ) - (a:ℝ) * (c:ℝ)) * m = 0 := by
    nlinarith [sq_nonneg (b : ℝ), sq_nonneg (a -c)]

  have h_key_relation_rat : ((a * b - 2 * c^2) : ℝ) + ((b^2 - a * c) : ℝ) * m = 0 := by
    convert h_key_relation_expanded using 2 <;> norm_cast <;> ring

  have m_is_irrational : Irrational m := by
    apply irrational_nrt_of_notint_nrt (3 : ℕ) (2 : ℕ)
    simp [h₁]
    contrapose! h₀
    cases' h₀ with h₀_h h₀_h
    aesop
    norm_cast at *
    classical
        have : h₀_h_1 ^ 6 = 4 := by (rw [← h₂]; ring)
        have : h₀_h_1 ^ 2 ≤ 2 := by nlinarith
        have : h₀_h_1 ≤ 2 := by nlinarith
        have : h₀_h_1 ≥ -2 := by nlinarith
        interval_cases h₀_h_1 <;> norm_num at *
    norm_num

  have b_sq_minus_ac_eq_0 : b^2 - a * c = 0 := by
    have h_coeff_m : (b ^ 2 - a * c : ℚ) = 0
    rw [Irrational] at m_is_irrational
    contrapose! m_is_irrational
    field_simp [h₀, h₁, h₃]
    use ↑(b ^ 2 - a * c)⁻¹ * (2 * c ^ 2 - a * b)
    field_simp [h₀.1.ne'] at *
    rw [div_eq_iff] <;> (try (nlinarith!))
    unhygienic norm_cast
    rw [h_coeff_m]

  have ab_minus_2c_sq_eq_0 : a * b - 2 * c^2 = 0 := by
    rw_mod_cast [b_sq_minus_ac_eq_0] at h_key_relation_rat
    simp at h_key_relation_rat
    norm_cast at h_key_relation_rat <;>
    exact_mod_cast h_key_relation_rat

  have h_b2_eq_ac : b^2 = a * c := by
    linarith

  have h_ab_eq_2c2 : a * b = 2 * c^2 := by
    linarith

  have c_ne_zero_implies_a : c ≠ 0 → a = b^2 / c := by
    intro c_non_zero
    rw [h_b2_eq_ac]
    field_simp [(show c ≠ (0 : ℚ) by assumption).symm]

  have c_ne_zero_implies_b3_eq_2c3 : c ≠ 0 → b^3 = 2 * c^3 := by
    intro c_ne_zero
    rw [c_ne_zero_implies_a c_ne_zero] at h_ab_eq_2c2
    replace c_ne_zero_implies_a := c_ne_zero_implies_a c_ne_zero
    field_simp [c_ne_zero] at h_ab_eq_2c2
    linear_combination h_ab_eq_2c2

  have c_ne_zero_implies_rat_cubed_eq_2 : c ≠ 0 → (b / c)^3 = (2:ℚ) := by
    intro c_ne_zero
    specialize c_ne_zero_implies_b3_eq_2c3 c_ne_zero
    field_simp
    exact c_ne_zero_implies_b3_eq_2c3

  have no_rational_cube_root_of_2 : ∀ (q : ℚ), q^3 ≠ (2:ℚ) := by
    intro q
    intro h
    have h_cube := h
    cases' q with n d h
    apply_fun (fun x => x.num) at h
    simp at h
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩  := Int.even_or_odd n <;> ring_nf at h <;> norm_cast at h <;> omega

  have h_c_is_zero : c = 0 := by
    by_contra c_ne_zero
    have contradicting_rational_cube := c_ne_zero_implies_rat_cubed_eq_2 c_ne_zero
    exact no_rational_cube_root_of_2 (b / c) contradicting_rational_cube

  have h_b_sq_is_zero : b^2 = 0 := by
    rw [h_c_is_zero] at h_b2_eq_ac
    linarith

  have h_b_is_zero : b = 0 := by
    rw [ pow_eq_zero h_b_sq_is_zero]

  have h_a_is_zero_from_h3 : (a:ℝ) + (0:ℝ) * m + (0:ℝ) * n = 0 := by
    simp [*]
    simp_all

  have h_a_is_zero : a = 0 := by
    simp_all

  exact ⟨ h_a_is_zero, h_b_is_zero, h_c_is_zero ⟩
