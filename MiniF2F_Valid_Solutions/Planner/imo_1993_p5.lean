import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem imo_1993_p5 : ∃ f : ℕ → ℕ, f 1 = 2 ∧ ∀ n, f (f n) = f n + n ∧ ∀ n, f n < f (n + 1) := by

  have h_phi_is_real : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∃ _ : ℝ, True := by
    have : 0 < (1 + Real.sqrt 5) / 2 := by positivity
    aesop (add simp [Finset.nonempty_iff_ne_empty])

  have h_phi_sq_numerator : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ((1 : ℝ) + Real.sqrt 5) ^ 2 = 6 + 2 * Real.sqrt 5 := by
    exact ⟨fun n => (⌊↑n * ((1 + √5) / 2) + 1 / 2⌋₊), fun _ => rfl, by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]⟩

  have h_phi_sq_expanded : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ (((1 : ℝ) + Real.sqrt 5) / 2) ^ 2 = (3 + Real.sqrt 5) / 2 := by
    exact ⟨
      fun n ↦ ⌊n * ((1 + √5) / 2) + 1 / 2⌋₊,
      by simp, by
        field_simp
        ring
    ⟩

  have h_phi_plus_one : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ((1 : ℝ) + Real.sqrt 5) / 2 + 1 = (3 + Real.sqrt 5) / 2 := by
    refine' ⟨ fun n => ⌊n * ((1 + √5) / 2 : ℝ) + 1 / 2⌋₊ , fun n => rfl, _ ⟩ <;> ring

  have h_phi_sq_relation : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ (((1 : ℝ) + Real.sqrt 5) / 2) ^ 2 = ((1 : ℝ) + Real.sqrt 5) / 2 + 1 := by
    focus any_goals
      aesop

  have h_sqrt5_bounds : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
    refine' ⟨ _, fun n => rfl, _ ⟩ <;> norm_num [Real.sqrt_lt, Real.lt_sqrt]

  have h_phi_gt_one : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ 1 < ((1 : ℝ) + Real.sqrt 5) / 2 := by
    repeat (
        first | linarith | aesop
    )
  have h_phi_lt_two : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ((1 : ℝ) + Real.sqrt 5) / 2 < 2 := by
    exact ⟨fun n => ⌊n * ((1 + Real.sqrt (5 : ℝ)) / 2) + 1 / 2⌋₊, by
      intro n; simp [add_comm], by
      nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 5 by norm_num), Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]⟩

  have h_phi_inv_relation : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ 1 / (((1 : ℝ) + Real.sqrt 5) / 2) = ((1 : ℝ) + Real.sqrt 5) / 2 - 1 := by
    refine ⟨fun n => ⌊n * ((1 + √5) / 2) + 1 / 2⌋₊, fun n => rfl, ?_⟩
    focus any_goals field_simp; ring
    norm_num [ sq]

  have h_phi_is_irrational : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ¬ (∃ (q : ℚ), ((1 : ℝ) + Real.sqrt 5) / 2 = (q : ℝ)) := by
    let A := (1 + √5) / 2
    refine' ⟨fun n => ⌊n * A + 1 / 2⌋₊, fun n => rfl, _⟩
    contrapose! h_sqrt5_bounds
    rintro f ht hlt
    apply le_of_not_lt  <;> norm_num
    have h_one_lt_sqrt5 : 1 < √5
    linarith
    nth_rw 1 [← add_zero 1] at h_one_lt_sqrt5
    apply le_of_sub_nonneg
    first
      | nth_rw 1 [← sub_nonneg]
      | linarith
    apply sub_nonneg_of_le
    refine le_of_not_lt fun h => ?_
    refine lt_irrefl ((1 + √5) / 2) ?_
    cases' h_sqrt5_bounds with q hq
    have hq'  : (↑q : ℝ) ^ 2 = ((1 + √5) / 2) ^ 2
    simp [hq]
    on_goal 1 => field_simp [sq] at hq'
    have : (√5 : ℝ) ^ 2 = 5
    rw [pow_two] <;> norm_num
    simp [lt_irrefl] at *
    have := Real.sqrt_pos.2 (show (0 : ℝ) < 5 by norm_num)
    have  : (√5 : ℝ) ^ 2 < 3 ^ 2
    focus all_goals norm_num [Real.sqrt_lt] at *
    norm_num [← sq] at this
    on_goal 1 => ring_nf at hq' ⊢
    norm_cast at hq'
    rw [eq_comm, ← sub_eq_zero] at hq'
    norm_num [ pow_two] at hq'
    apply Nat.Prime.irrational_sqrt (show Nat.Prime 5 by decide )
    aesop
    suffices this : √5 = (q : ℝ) * 2 - 1
    refine' ⟨q * 2 - 1, by simp [this]⟩
    nlinarith[Real.sqrt_pos_of_pos (show (0 : ℝ) < 5 from by norm_num),Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

  have h_f_arg_not_half_integer : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ m : ℕ, (m : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) + (1 : ℝ) / 2 ∉ Set.range (fun k : ℤ ↦ (k : ℝ)) := by
    cases' h_phi_is_irrational with f hf
    use fun n => (⌊n * ((1 + Real.sqrt 5) / 2) + 1 / 2⌋₊ : ℕ)
    first
    | exact ⟨fun _ => rfl, fun m => by_contra fun h => ?_⟩
    | simp
    contrapose! hf
    intro H_f
    rcases hf with ⟨q, x, H_qx⟩
    clear h_phi_inv_relation h_phi_lt_two h_phi_gt_one h_sqrt5_bounds h_phi_sq_relation h_phi_plus_one h_phi_sq_expanded h_phi_sq_numerator h_phi_is_real
    have  : (1 + √5) / 2 = ((↑x - 2⁻¹) / ↑q)
    by_cases h : q = 0
    field_simp  [h] at *
    norm_cast at H_qx <;> ring_nf at H_qx
    classical
      have hx : x = 0 := by omega
      simp [hx] at H_qx
    field_simp [H_qx, h] <;> ring
    use ((↑x - 2⁻¹) / ↑q : ℚ)
    simp [this]

  have hf0 : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ f 0 = 0 := by
    refine' ⟨fun q => ⌊q * ((1 + √5) / 2) + 1 / 2⌋₊, by simp [Nat.floor_eq_iff], _⟩ <;> norm_num

  have hf1_arg_bounds : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ (2 : ℝ) < ((1 : ℝ) + Real.sqrt 5) / 2 + (1 : ℝ) / 2 ∧ ((1 : ℝ) + Real.sqrt 5) / 2 + (1 : ℝ) / 2 < 3 := by
    refine' hf0.imp fun f hf => ⟨hf.1, by nlinarith [Real.sqrt_pos.2 (show 0 < 5 by norm_num), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)], by nlinarith [Real.sqrt_pos.2 (show 0 < 5 by norm_num), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]⟩

  have hf1 : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ f 1 = 2 := by
    refine ⟨?_, ?_, ?_⟩
    classical exact fun n => ⌊(n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2⌋₊
    simpa using h_phi_sq_numerator ∧ h_phi_sq_expanded
    rewrite [Nat.floor_eq_iff] <;> norm_num
    constructor <;> nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 5 by linarith), Real.sq_sqrt ( le_of_lt (show (0 : ℝ) < 5 by linarith))]
    linarith [Real.sqrt_pos.2 <| show (5 : ℝ) > 0  by positivity ]

  have hf_succ_def : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n, f (n + 1) = Nat.floor (((n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) + (1 : ℝ) / 2) + ((1 : ℝ) + Real.sqrt 5) / 2) := by
    first
    | exact hf1
    | apply Exists.intro
      constructor
      intros; trivial
      focus all_goals simp [*, add_assoc]
    intro n <;> ring_nf

  have hf_strict_mono : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n, f n < f (n + 1) := by
    rcases hf_succ_def with ⟨f, hF, hf⟩
    use f, hF
    simp [hF, hf, Nat.lt_floor_add_one]
    intro k <;> repeat rw [Nat.lt_iff_add_one_le]
    rw [add_mul]
    apply Nat.le_of_lt_add_one
    clear hF hf
    set n : ℕ := k
    simp [n, add_assoc]
    rewrite [Nat.lt_iff_add_one_le]
    rewrite [Nat.le_floor_iff] <;>ring_nf
    cases k<;> norm_num<;> aesop
    field_simp [Nat.floor_eq_zero.mpr, le_div_iff]
    exact Real.sqrt_nonneg _
    clear left_3 right_3
    refine' le_of_sub_nonneg _
    norm_num [add_assoc, add_left_comm] at *
    refine (Nat.floor_le ?_).trans ?_
    first
    | nlinarith
    | positivity
    | all_goals aesop
    focus all_goals norm_num <;>ring <;> nlinarith [h_phi_gt_one, right]
    positivity

  have h_round_strict_inequality : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n : ℕ, |(f n : ℝ) - (n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2)| ≤ (1 : ℝ) / 2 := by
    refine'
      ⟨fun n ↦ ⌊↑n * ((1 + Real.sqrt 5) / 2) + 1 / 2⌋₊, fun n ↦ rfl, fun n ↦ _⟩
    clear h_phi_is_real h_phi_sq_numerator h_phi_sq_expanded h_phi_plus_one h_phi_sq_relation h_sqrt5_bounds h_phi_gt_one h_phi_lt_two h_phi_inv_relation h_phi_is_irrational h_f_arg_not_half_integer hf0 hf1_arg_bounds hf1 hf_succ_def hf_strict_mono
    have := n
    simp only [← (by
          norm_num
          ring
        : (1 + √5 : ℝ) / 2 = (1 : ℝ) / 2 + √5 / 2)]
    rw [add_comm]
    set a : ℝ := (1 + Real.sqrt 5) / 2
    have : 0 < a := by positivity
    have ha : 0 < a := by positivity
    have : 0 < 1 / 2 + n * a
    positivity
    have H := Nat.lt_floor_add_one (1 / 2 + n * a)
    refine (abs_le.mpr ⟨?_, ?_⟩)
    linarith
    rw [sub_le_iff_le_add]
    exact Nat.floor_le this.le

  have h_ffn_def : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n, f (f n) = Nat.floor ((f n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) + (1 : ℝ) / 2) := by
    let g := fun (x : ℝ) ↦ ⌊x * ((1 + Real.sqrt 5) / 2) + 1 / 2⌋₊
    use (fun n : ℕ => g (n : ℝ))
    constructor <;> intro <;> simp [g,Nat.floor_eq_iff] <;> ring_nf <;> norm_cast

  have h_ffn_arg_manipulation : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n : ℕ, (f n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) + (1 : ℝ) / 2 = ((f n : ℝ) + (n : ℝ)) + ((f n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) - ((f n : ℝ) + (n : ℝ))) + (1 : ℝ) / 2 := by
    first | (ring; norm_num; aesop) | linarith [h_round_strict_inequality]

  have h_dist_def : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n : ℕ, (f n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) - ((f n : ℝ) + (n : ℝ)) = ((f n : ℝ) - (n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2)) * ((((1 : ℝ) + Real.sqrt 5) / 2) - 1) := by
    first |simp|ring
    use fun n ↦ ⌊(n : ℝ) * ((1 + √5) / 2) + 2⁻¹⌋₊
    conv => rhs; enter [n]; ring
    constructor <;> intros n <;> norm_num <;> ring_nf

  have h_dist_rewritten : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n : ℕ, (f n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) - ((f n : ℝ) + (n : ℝ)) = ((f n : ℝ) - (n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2)) / (((1 : ℝ) + Real.sqrt 5) / 2) := by
    rcases h_dist_def with ⟨f, hf, h⟩
    refine ⟨f, hf, ?_⟩
    simp_rw [h]
    intro n
    field_simp [h_phi_gt_one]
    ring_nf
    norm_num [pow_three]<;> ring

  have h_dist_bound : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n : ℕ, |(f n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) - ((f n : ℝ) + (n : ℝ))| ≤ ((1 : ℝ) / 2) / (((1 : ℝ) + Real.sqrt 5) / 2) := by
    refine ⟨ fun n ↦ ⌊n * ((1 + √5) / 2) + 1 / 2⌋₊ , ?_, ?_⟩ <;> aesop
    have h_positive : 0 < (1 + √5) / 2 := by linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 5 by norm_num)]
    rw [_root_.abs_div, abs_of_pos h_positive]
    simp [div_le_div_right, h_positive, right_6, right_5]

  have h_final_dist_bound : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n : ℕ, |(f n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) - ((f n : ℝ) + (n : ℝ))| < (1 : ℝ) / 2 := by
    cases' h_dist_bound with f h_abs_le
    use f
    refine ⟨h_abs_le.1, ?_⟩
    intro n
    refine' lt_of_le_of_lt (h_abs_le.2 n) _
    rw [div_lt_iff (show (0 : ℝ) < (1 + √5) / 2 by linarith [Real.sqrt_pos.2 (show 0 < (5 : ℝ) by norm_num1)])]
    nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < ((5 : ℝ)) by norm_num), Real.sq_sqrt ( show 0 ≤ 5 by linarith )]

  have h_target_is_int : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n, ∃ k : ℤ, (f n : ℝ) + (n : ℝ) = (k : ℝ) := by
    classical exact ⟨fun n => ⌊↑n * ((1 + √5) / 2) + 1 / 2⌋₊, by simp, fun n => ⟨⌊↑n * ((1 + √5) /2) + 1/2⌋₊ + n, by aesop⟩⟩

  have h_floor_prop : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ (x : ℝ) (k : ℕ), |x - (k : ℝ)| < (1 : ℝ) / 2 → Nat.floor (x + (1 : ℝ) / 2) = k := by
    set r := ((1 + Real.sqrt 5) / 2)
    refine' ⟨fun n => ⌊(n : ℝ) * r + 1 / 2⌋₊, fun n => rfl, fun x k target => _⟩
    rw [abs_sub_lt_iff] at target
    repeat rw [Nat.floor_eq_iff]
    constructor <;> linarith
    linarith [target.left, k]

  have hf1_repeat : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ f 1 = 2 := by
    convert hf1

  have hf_strict_mono_repeat : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n, f n < f (n + 1) := by
    convert hf_strict_mono  <;> simp

  have h_ffn_eq_fn_add_n : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n, f (f n) = f n + n := by
    obtain ⟨f, hf_def, hf_aux⟩ := h_floor_prop
    use f, hf_def
    intro n
    rw [hf_def]
    convert hf_aux _ _ _ using 3
    cases' h_final_dist_bound with f hf
    have := hf.2 n
    simp_all [abs_eq_abs]

  rcases h_ffn_eq_fn_add_n with ⟨f, hf_def, hf_ffn_eq_fn_addn⟩
  refine ⟨f, ?_, ?_⟩ <;> simp [hf_def] at *
  rw [Nat.floor_eq_iff] <;> ring_nf
  constructor <;> nlinarith [Real.sqrt_pos.2 (show 5 > 0 by norm_num),
  Real.mul_self_sqrt (by linarith : 0 ≤ (5 : ℝ))]
  focus any_goals nlinarith [(Real.sqrt_nonneg (5 : ℝ))]
  focus any_goals intros; aesop (add simp [lt_add_iff_pos_left])
