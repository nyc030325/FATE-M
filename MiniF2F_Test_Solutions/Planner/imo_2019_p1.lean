import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem imo_2019_p1
  (f : ℤ → ℤ) :
  ((∀ a b, f (2 * a) + (2 * f b) = f (f (a + b))) ↔ (∀ z, f z = 0 \/ ∃ c, ∀ z, f z = 2 * z + c)) := by

  have h_ff_b : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (∀ b, f 0 + 2 * f b = f (f b)) := by
    intro hf b
    simpa using hf 0 b

  have h_ff_a : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (∀ a, f (2 * a) + 2 * f 0 = f (f a)) := by
    intros h_1 a <;> specialize h_1 a 0 <;> simp [add_comm] at * <;> omega

  have h_f_2z : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (∀ z, f (2 * z) = 2 * f z - f 0) := by
    intros hpf z   <;> have := h_ff_a hpf z  <;> have := h_ff_b hpf z  <;> linarith

  have h_f2_and_fb : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (∀ b, f 2 + 2 * f b = f (f (b + 1))) := by
    intro h_z a
    specialize h_z (1) a
    simp_all [Int.add_comm, h_z]

  have h_f2_value : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (f 2 = 2 * f 1 - f 0) := by
    intros h_fe            <;>
    have h_f2_and_ff1 := h_f2_and_fb h_fe            <;>
    ring_nf at *            <;>
    linarith [
      h_f_2z h_fe 1,
      h_f2_and_ff1 0,
      h_fe 1 0,
      h_fe 0 0,
      h_fe 0 1
    ]

  have h_ff_b_plus_1 : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (∀ b, f (f (b + 1)) = f 0 + 2 * f (b + 1)) := by
    intros h_z_z
    intro b
    let contra := h_z_z 0 (b + 1)
    simp at contra
    exact contra.symm

  have h_recurrence_raw : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (∀ b, f 2 + 2 * f b = f 0 + 2 * f (b + 1)) := by
    intro h z  <;>linarith[ h_f2_and_fb h z, h_f2_value h,  h_ff_b_plus_1 h z]

  have h_recurrence_subst : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (∀ b, (2 * f 1 - f 0) + 2 * f b = f 0 + 2 * f (b + 1)) := by
    intros h_all b    <;> linarith [h_f2_value h_all, h_recurrence_raw h_all b]

  have h_const_diff : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (∀ z, f (z + 1) - f z = f 1 - f 0) := by
    intros h_integers z  <;> linarith [(h_recurrence_subst h_integers) z]

  have h_f_is_linear_form : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (∀ z, f z = (f 1 - f 0) * z + f 0) := by
    intro h_z
    have h_base := h_z 0 0
    simp [add_comm] at h_base
    have h_step := h_const_diff h_z
    intro z
    <;> induction' z using Int.induction_on with z ih z ih
    simp
    have hf := h_step (z : ℤ)
    repeat (open Int in linarith)
    have h := h_step ((- (z : ℤ))  )
    have h' :=
      h_step ((- (z : ℤ)) - 1)
    norm_num  at  *  <;>
    linarith  [h', ih]

  have h_subst_in_fe : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (∀ a b, ((f 1 - f 0) * (2 * a) + f 0) + 2 * ((f 1 - f 0) * b + f 0) = (f 1 - f 0) * ((f 1 - f 0) * (a + b) + f 0) + f 0) := by
    intro h_lin a b
    rw [← (h_f_is_linear_form h_lin), ← (h_f_is_linear_form h_lin)]
    rw [h_lin a b]
    rw [h_f_is_linear_form h_lin]
    rw [h_f_is_linear_form h_lin (a + b)]

  have h_slope_relation : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → ((2 : ℤ) * (f 1 - f 0) = (f 1 - f 0) * (f 1 - f 0)) := by
    intro fe
    linarith [h_subst_in_fe fe 0 0,  h_subst_in_fe fe 1 0, h_subst_in_fe fe 0 1]

  have h_slope_is_0_or_2 : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (f 1 - f 0 = 0 ∨ f 1 - f 0 = 2) := by
    intro h_e0f0
    specialize h_slope_relation h_e0f0
    rcases em (f 1 - f 0 = 0) with a_l | a_l
    exact Or.inl a_l
    apply or_iff_not_imp_left.2 _
    intro h_nz
    apply mul_left_cancel₀ h_nz <;>
        nlinarith

  have h_case_slope_eq_0_implies_intercept_is_zero : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (f 1 - f 0 = 0 → f 0 = 0) := by
    intro h_fe h_diff_zero
    have h_func_constant := h_f_is_linear_form h_fe
    simp only [h_diff_zero, zero_mul, zero_add] at h_func_constant
    have h_f0_eq := h_fe 0 0
    simp [mul_zero, h_func_constant, add_left_inj] at h_f0_eq <;> linarith

  have h_case_slope_eq_0_implies_f_is_zero : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (f 1 - f 0 = 0 → (∀ z, f z = 0)) := by
    intros h_relation h_slope_is_0 z
    specialize h_f_is_linear_form h_relation z
    rw [h_f_is_linear_form, h_slope_is_0, zero_mul, zero_add, eq_comm]
    exact (h_case_slope_eq_0_implies_intercept_is_zero h_relation h_slope_is_0).symm

  have h_case_slope_eq_2_implies_intercept_ok : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (f 1 - f 0 = 2 → ((2 : ℤ) - (f 1 - f 0)) * f 0 = 0) := by
    intro h_fe h_slope
    rw [h_slope]
    ring

  have h_case_slope_eq_2_implies_f_is_linear : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (f 1 - f 0 = 2 → (∀ z, f z = 2 * z + f 0)) := by
    intro h_recurrence h_slope z
    calc
      f z = (f 1 - f 0) * z + f 0 :=  h_f_is_linear_form h_recurrence z
      _  = (2           ) * z + f 0 := by rw [h_slope]

  have h_case_slope_eq_2_implies_exists_c : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → (f 1 - f 0 = 2 → (∃ c, ∀ z, f z = 2 * z + c)) := by
    exact λ h he ↦
      ⟨f 0, h_case_slope_eq_2_implies_f_is_linear h he⟩

  have h_forward_proof : (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) → ((∀ z, f z = 0) ∨ (∃ c, ∀ z, f z = 2 * z + c)) := by
    intro fe
    cases (h_slope_is_0_or_2 fe) with
    | inl it_is_zero =>
      left
      apply (h_case_slope_eq_0_implies_f_is_zero fe it_is_zero)
    | inr it_is_two =>
      right
      apply (h_case_slope_eq_2_implies_exists_c fe it_is_two)

  have h_reverse_proof : ((∀ z, f z = 0) ∨ (∃ c, ∀ z, f z = 2 * z + c)) → (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) := by
    rintro (h_output_fe_1 | ⟨c, h_output_fe_2⟩) a b
    simp[h_output_fe_1]
    simp only [h_output_fe_2]
    ring

  simp [forall_or_right, or_comm, h_forward_proof, h_reverse_proof]
  exact ⟨h_forward_proof, h_reverse_proof⟩
