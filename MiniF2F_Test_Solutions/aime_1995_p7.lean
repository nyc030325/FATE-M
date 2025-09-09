import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem aime_1995_p7
  (k m n : ℕ)
  (t : ℝ)
  (h₀ : 0 < k ∧ 0 < m ∧ 0 < n)
  (h₁ : Nat.gcd m n = 1)
  (h₂ : (1 + Real.sin t) * (1 + Real.cos t) = 5/4)
  (h₃ : (1 - Real.sin t) * (1- Real.cos t) = m/n - Real.sqrt k):
  k + m + n = 27 := by

  have h_S_sq_identity : (Real.sin t + Real.cos t) ^ 2 = 1 + 2 * Real.sin t * Real.cos t
  repeat' linarith [h₂, h₃, Real.sin_sq_add_cos_sq t, Real.sqrt_nonneg k]

  have h_P_in_terms_of_S : Real.sin t * Real.cos t = ((Real.sin t + Real.cos t) ^ 2 - 1) / (2 : ℝ)
  repeat' rw [h_S_sq_identity]; ring

  have h_S_substitution : (Real.sin t + Real.cos t) + ((Real.sin t + Real.cos t) ^ 2 - 1) / (2 : ℝ) = (1 : ℝ)  / 4
  ring_nf at * <;>
  try linarith

  have h_S_quadratic_form : 2 * (Real.sin t + Real.cos t) ^ 2 + 4 * (Real.sin t + Real.cos t) - 3 = 0
  first | nlinarith  | rw [eq_comm]

  have h_discriminant : (4 : ℝ) ^ 2 - 4 * (2 : ℝ) * (-3 : ℝ) = 40
  classical
    ring

  have h_S_solutions : Real.sin t + Real.cos t = ((-4) + Real.sqrt 40) / (4 : ℝ) ∨ Real.sin t + Real.cos t = ((-4) - Real.sqrt 40) / (4 : ℝ)
  focus all_goals apply or_iff_not_imp_right.mpr
  exact fun local_nontriviality ↦
    mul_left_cancel₀ (sub_ne_zero_of_ne local_nontriviality)     <| by nlinarith [Real.sq_sqrt (by norm_num : (40 : ℝ) ≥ 0)]

  have h_sqrt_40_simp : Real.sqrt 40 = 2 * Real.sqrt 10
  simp [show (40:ℝ) = 2^2 * 10 by norm_num, Real.sqrt_mul]
    <;> norm_num

  have h_S_solutions_simp : Real.sin t + Real.cos t = (-2 + Real.sqrt 10) / (2 : ℝ) ∨ Real.sin t + Real.cos t = (-2 - Real.sqrt 10) / (2 : ℝ)
  refine h_S_solutions.imp (fun x => ?_) (fun x => ?_) <;> field_simp [h_sqrt_40_simp] at * <;> linarith

  have h_S_bounds : -(Real.sqrt 2) ≤ Real.sin t + Real.cos t ∧ Real.sin t + Real.cos t ≤ Real.sqrt 2
  cases' h_S_solutions_simp with lhs rhs
  split_ands <;> nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num),
    Real.sq_sqrt two_pos.le, sq_nonneg (sin t - cos t), neg_one_le_sin t, neg_one_le_cos t]
  constructor<;>nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 10, Real.sq_sqrt two_pos.le, Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num), Real.neg_one_le_sin t, Real.sin_le_one t, Real.neg_one_le_cos t, Real.cos_le_one t]

  have h_neg_sol_lower_bound_check : (-2 - Real.sqrt 10) / (2 : ℝ) < -(Real.sqrt 2)
  nlinarith [Real.sqrt_pos.2 two_pos, Real.sqrt_pos.2 (show (0 : ℝ) < 10 by norm_num),
  Real.sq_sqrt two_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]

  have h_S_val : Real.sin t + Real.cos t = (-2 + Real.sqrt 10) / (2 : ℝ)
  rcases h_S_solutions_simp with (h_A | h_A) <;> linarith [Real.sqrt_pos.mpr two_pos]

  have h_P_val_from_S : Real.sin t * Real.cos t = (1 : ℝ) / 4 - ((-2 + Real.sqrt 10) / (2 : ℝ))
  rw [h_P_in_terms_of_S] <;> try linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)] <;> linarith

  have h_P_val_simp : Real.sin t * Real.cos t = (5 - 2 * Real.sqrt 10) / (4 : ℝ)
  convert h_P_val_from_S using 1 <;>
                                            ring

  have h_expand_h₃ : 1 - (Real.sin t + Real.cos t) + Real.sin t * Real.cos t = (↑m : ℝ) / (↑n : ℝ) - Real.sqrt (↑k : ℝ)
  linear_combination (norm := ring_nf) h₃

  have h_subst_into_h₃ : 1 - ((-2 + Real.sqrt 10) / (2 : ℝ)) + (5 - 2 * Real.sqrt 10) / (4 : ℝ) = (↑m : ℝ) / (↑n : ℝ) - Real.sqrt (↑k : ℝ)
  simp_all <;> field_simp <;> ring

  have h_lhs_simplified : 1 - ((-2 + Real.sqrt 10) / (2 : ℝ)) + (5 - 2 * Real.sqrt 10) / (4 : ℝ) = (13 : ℝ) / 4 - Real.sqrt 10
  ring

  have h_main_equality : (13 : ℝ) / 4 - Real.sqrt 10 = (↑m : ℝ) / (↑n : ℝ) - Real.sqrt (↑k : ℝ)
  simp_all [Real.sqrt_eq_iff_sq_eq]

  have h_rearranged_equality : (13 : ℝ) / 4 - (↑m : ℝ) / (↑n : ℝ) = Real.sqrt 10 - Real.sqrt (↑k : ℝ)
  linarith

  have h_sqrt10_irrational : Irrational (Real.sqrt 10)
  refine irrational_sqrt_ofNat_iff.mpr ?_
  norm_num [IsSquare]
  intro p hp
  obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := Nat.even_or_odd p <;> ring_nf at hp <;> norm_cast at hp <;>
      omega

  have h_lhs_rational : ∃ q : ℚ, (13 : ℝ) / 4 - (↑m : ℝ) / (↑n : ℝ) = ↑q
  exact ⟨13 / 4 - (m : ℚ) / n,  by field_simp [h₀.1.ne', h₀.2.1.ne']⟩

  have h_sqrt_k_irrational : Irrational (Real.sqrt (↑k : ℝ))
  rw [Irrational]
  set s := √(k : ℝ)
  contrapose! h_sqrt10_irrational
  simp [Irrational, h_sqrt10_irrational]
  obtain ⟨x,hx⟩:= h_sqrt10_irrational
  have H := h_rearranged_equality
  use x + 13 / 4 - ↑m / ↑n
  simp [hx, H, sub_add_eq_add_sub]
  linarith [@Nat.cast_inj ℝ]

  have h_irrational_arg_rearrangement : ((13 : ℝ) / 4 - (↑m : ℝ) / (↑n : ℝ)) + Real.sqrt (↑k : ℝ) = Real.sqrt 10
  first | nlinarith | have h_matches := h_rearranged_equality

  have h_squaring_irrational_arg : (((13 : ℝ) / 4 - (↑m : ℝ) / (↑n : ℝ)) + Real.sqrt (↑k : ℝ)) ^ 2 = 10
  simp [h_irrational_arg_rearrangement]

  have h_expanded_square : ((13 : ℝ) / 4 - (↑m : ℝ) / (↑n : ℝ)) ^ 2 + (↑k : ℝ) + 2 * ((13 : ℝ) / 4 - (↑m : ℝ) / (↑n : ℝ)) * Real.sqrt (↑k : ℝ) = 10
  rw [add_sq, sq_sqrt (Nat.cast_nonneg k)] at h_squaring_irrational_arg
  convert h_squaring_irrational_arg using 1 <;> ring_nf

  have h_isolate_irrational_term : 2 * ((13 : ℝ) / 4 - (↑m : ℝ) / (↑n : ℝ)) * Real.sqrt (↑k : ℝ) = 10 - (↑k : ℝ) - ((13 : ℝ) / 4 - (↑m : ℝ) / (↑n : ℝ)) ^ 2
  linarith

  have h_rhs_rational : ∃ q : ℚ, 10 - (↑k : ℝ) - ((13 : ℝ) / 4 - (↑m : ℝ) / (↑n : ℝ)) ^ 2 = ↑q
  use 10 - k - (13 / 4 - m / n) ^ 2
  norm_num

  have h_rational_coeff_is_zero : (13 : ℝ) / 4 - (↑m : ℝ) / (↑n : ℝ) = 0
  obtain ⟨q, h_q⟩ := h_lhs_rational
  rw [h_q]
  have h_eventually_rational := h_isolate_irrational_term
  norm_num [h_q] at h_eventually_rational
  by_contra h_q_nonneg
  have h : √(k : ℝ) = (10 - (k : ℚ) - q ^ 2) / (2 * q)
  apply eq_div_of_mul_eq
  refine mul_ne_zero two_ne_zero (by assumption)
  convert h_eventually_rational using 1 <;> ring
  refine h_sqrt_k_irrational ?_
  use ((10 - ↑↑k - ↑q ^ 2) / (2 * ↑q))
  field_simp
  field_simp [h]

  have h_k_equation : 10 - (↑k : ℝ) - 0 = 0
  have step1 : (13 : ℝ) / 4 - m / n = 0 := h_rational_coeff_is_zero
  on_goal 1 =>
    have step2 := h_rearranged_equality.symm
    simp_all

  have k_val : k = 10
  simp only [sub_zero, sub_eq_zero] at h_k_equation
  norm_cast at h_k_equation <;>
  try linarith

  have h_mn_cross_mul_nat : 4 * m = 13 * n
  simp [eq_comm] at h_rational_coeff_is_zero
  field_simp  at h_rational_coeff_is_zero
  field_simp [h₀.2.1.ne', h₀.2.2.ne'] at h_rational_coeff_is_zero
  simp only [eq_sub_iff_add_eq, zero_add] at h_rational_coeff_is_zero
  norm_cast at h_rational_coeff_is_zero

  have h_coprime : Nat.Coprime 13 4
  decide

  have m_val : m = 13
  repeat rw [coprime_iff_gcd_eq_one] at h_coprime
  have : 13 ∣ m
  apply Nat.dvd_of_mod_eq_zero
  rw [mul_comm] at h_mn_cross_mul_nat
  rw [show m = 13 * (n / 4)  by omega]
  simp [mul_comm 13]
  obtain ⟨m', rfl⟩ := this
  have h_n_value : n = 4 * m' := by linarith
  revert h₁
  simp [h_n_value, Nat.gcd_mul_right, Nat.gcd_self ]

  have n_val : n = 4
  linarith

  norm_num [k_val,m_val,n_val]
