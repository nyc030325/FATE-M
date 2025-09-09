import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem imo_1993_p5 : ∃ f : ℕ → ℕ, f 1 = 2 ∧ ∀ n, f (f n) = f n + n ∧ ∀ n, f n < f (n + 1) := by

  have h_phi_is_real : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∃ _ : ℝ, True
  classical
  aesop
  have h_phi_sq_numerator : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ((1 : ℝ) + Real.sqrt 5) ^ 2 = 6 + 2 * Real.sqrt 5
  refine' ⟨_, fun n => rfl, _⟩ <;>
  linarith [ Real.sqrt_pos.2 (show 0 < 5 by norm_num),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have h_phi_sq_expanded : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ (((1 : ℝ) + Real.sqrt 5) / 2) ^ 2 = (3 + Real.sqrt 5) / 2
  field_simp [add_sq] at *
  exact ⟨h_phi_sq_numerator.1, by ring⟩
  have h_phi_plus_one : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ((1 : ℝ) + Real.sqrt 5) / 2 + 1 = (3 + Real.sqrt 5) / 2
  focus all_goals ring_nf at *; aesop
  have h_phi_sq_relation : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ (((1 : ℝ) + Real.sqrt 5) / 2) ^ 2 = ((1 : ℝ) + Real.sqrt 5) / 2 + 1
  simp_all [div_pow, div_add_div, add_sq, mul_add]
  have h_sqrt5_bounds : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3
  refine' h_phi_plus_one.imp fun f H ↦ ⟨H.1, by norm_num [Real.lt_sqrt, Real.sqrt_lt]⟩
  have h_phi_gt_one : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ 1 < ((1 : ℝ) + Real.sqrt 5) / 2
  refine' h_sqrt5_bounds.imp fun f H =>  ⟨fun n => H.1 n, by linarith [H.2.1]⟩
  have h_phi_lt_two : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ((1 : ℝ) + Real.sqrt 5) / 2 < 2
  refine' ⟨_, fun n => rfl, by nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 5 by norm_num1), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]⟩
  have h_phi_inv_relation : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ 1 / (((1 : ℝ) + Real.sqrt 5) / 2) = ((1 : ℝ) + Real.sqrt 5) / 2 - 1
  refine ⟨fun n => ⌊n * ((1 + Real.sqrt 5) / 2) + 1 / 2⌋₊, fun n => rfl, ?_⟩ <;>
    field_simp <;> ring_nf <;> norm_num
  have h_phi_is_irrational : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ¬ (∃ (q : ℚ), ((1 : ℝ) + Real.sqrt 5) / 2 = (q : ℝ))
  obtain ⟨f, _, h_fib⟩ := h_phi_is_real
  use (λ n => ⌊(n * ((1 + Real.sqrt 5) / 2) + 1 / 2 : ℝ)⌋₊)
  refine ⟨fun n  => rfl, ?_⟩
  rintro ⟨q, h_phi_eq_rational⟩
  apply Nat.Prime.irrational_sqrt (show Nat.Prime 5 by decide)
  refine ⟨q * 2 - 1, ?_⟩
  field_simp [h_phi_eq_rational] at *
  nlinarith! [ Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num1 ) ]
  have h_f_arg_not_half_integer : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ m : ℕ, (m : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) + (1 : ℝ) / 2 ∉ Set.range (fun k : ℤ ↦ (k : ℝ))
  try refine' ⟨ fun n => ⌊↑n * ((1 + Real.sqrt 5) / 2) + 1 / 2⌋₊, fun n => rfl, fun m => _⟩
  have h := h_phi_is_irrational
  obtain ⟨g, h_def, h_irrational⟩ := h
  contrapose! h_irrational with h_rational
  simp [Set.mem_range, Nat.cast_inj] at h_rational
  rcases h_rational with ⟨y, hyp⟩
  use (y - 2⁻¹) / m
  field_simp [hyp, add_comm]
  focus any_goals by_cases hm : (m : ℝ) = 0
  field_simp [ hm] at * <;>ring
  obtain ⟨m, hm⟩ := h_phi_is_real
  apply eq_of_sub_eq_zero
  let x := (1 + Real.sqrt 5) / 2
  exfalso
  have hx := mul_pos (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < √5 by norm_num)
  field_simp[lt_div_iff] at * <;> norm_num at *
  norm_cast at hyp
  obtain ⟨l, rfl⟩ | ⟨m, rfl⟩  := Int.even_or_odd y <;> ring_nf at hyp  <;> norm_cast at hyp  <;>
        omega
  apply eq_div_of_mul_eq (by positivity)
  ring_nf
  have hf0 : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ f 0 = 0
  refine' ⟨fun n ↦  Nat.floor $ n * ((1 + Real.sqrt 5) / 2)  + 1 / 2, fun n ↦ rfl, _⟩ <;> norm_num
  have hf1_arg_bounds : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ (2 : ℝ) < ((1 : ℝ) + Real.sqrt 5) / 2 + (1 : ℝ) / 2 ∧ ((1 : ℝ) + Real.sqrt 5) / 2 + (1 : ℝ) / 2 < 3
  refine ⟨fun n ↦ ⌊n * ((1 + Real.sqrt 5) / 2) + 1 / 2⌋₊,
              fun n ↦ rfl, ?_, ?_⟩ <;>
  nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 5 from by norm_num), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hf1 : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ f 1 = 2
  refine ⟨fun n =>⌊n * ((1 + Real.sqrt 5) / 2 )+ 1/2⌋₊,?_, ?_⟩ <;>
  norm_cast <;> simp [Nat.lt_succ_iff]
  rw [Nat.floor_eq_iff (by positivity)] <;> norm_num
  constructor <;> nlinarith [Real.sqrt_pos.2 (show 0 < 5 by norm_num),
      Real.sq_sqrt (show 0 ≤ 5 by norm_num : (0 : ℝ) ≤ 5)]
  have hf_succ_def : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n, f (n + 1) = Nat.floor (((n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) + (1 : ℝ) / 2) + ((1 : ℝ) + Real.sqrt 5) / 2)
  refine' ⟨fun n  => ⌊↑n * ((1 + √5) / 2) + 1 / 2⌋₊, fun n => rfl, fun n => _⟩ <;>
  aesop
  congr 1 <;> ring_nf <;> field_simp <;> try intros <;> linarith
  have hf_strict_mono : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n, f n < f (n + 1)
  rcases hf_succ_def with ⟨f, f_def, hf⟩
  use f, f_def
  simp only [hf, f_def] at*
  refine' fun n => _
  rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff]
  norm_cast
  <;> ring_nf
  simp [add_comm, add_left_comm, add_assoc]
  field_simp []
  have := Nat.floor_le (by positivity : 0 ≤ (1 + (↑n + ↑n * √5)) / 2)
  ring_nf at this ⊢
  refine le_trans this ?_
  by_contra
  cases n
  <;> norm_num at *
  <;> nlinarith [Real.sqrt_pos.2 (show 0 < 5 by norm_num),
    Real.sq_sqrt ( show 0 ≤ 5 by norm_num )]
  apply add_nonneg <;> nlinarith [Real.sqrt_pos.2 (show 0 < 5 by norm_num),
    Real.sq_sqrt (le_of_lt <| show (0 : ℝ) < 5 by norm_num)]
  have h_round_strict_inequality : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n : ℕ, |(f n : ℝ) - (n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2)| ≤ (1 : ℝ) / 2
  first | refine' hf0.imp fun f h ↦ _ | refine' hf1.imp fun f h ↦ _ | refine' hf_succ_def.imp fun f h ↦ _
  first | have _ := h.1 | have _ := h.2
  simp_all [abs_le, sub_le_iff_le_add]
  intros n <;> constructor <;> norm_num
  cases _root_.le_or_lt 0 n
  have := Nat.lt_floor_add_one (↑n * ((1 + √5) / 2) + 1 / 2)
  linarith[Nat.lt_floor_add_one (n * ((1 + √5) / 2) + 1 / 2)]
  linarith [ h]
  rw [add_comm]
  apply Nat.floor_le
  positivity
  have h_ffn_def : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n, f (f n) = Nat.floor ((f n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) + (1 : ℝ) / 2)
  classical aesop
  have h_ffn_arg_manipulation : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n : ℕ, (f n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) + (1 : ℝ) / 2 = ((f n : ℝ) + (n : ℝ)) + ((f n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) - ((f n : ℝ) + (n : ℝ))) + (1 : ℝ) / 2
  aesop (add simp [add_left_inj])
  have h_dist_def : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n : ℕ, (f n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) - ((f n : ℝ) + (n : ℝ)) = ((f n : ℝ) - (n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2)) * ((((1 : ℝ) + Real.sqrt 5) / 2) - 1)
  use fun n =>  ⌊n * ((1 + √5) / 2) + 1 / 2⌋₊
  constructor <;>
    intros <;> (try linarith)
  ring
  field_simp <;>
  group
  have h_dist_rewritten : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n : ℕ, (f n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) - ((f n : ℝ) + (n : ℝ)) = ((f n : ℝ) - (n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2)) / (((1 : ℝ) + Real.sqrt 5) / 2)
  convert h_dist_def using 3
  apply forall_congr'
  aesop (add simp division_def)
  have h_dist_bound : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n : ℕ, |(f n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) - ((f n : ℝ) + (n : ℝ))| ≤ ((1 : ℝ) / 2) / (((1 : ℝ) + Real.sqrt 5) / 2)
  refine ⟨fun (n : ℕ) ↦ ⌊(n : ℝ) * ((1 + √5) / 2) + 1 / 2⌋₊, ?_, ?_⟩ <;> aesop
  rw [ abs_div]
  gcongr
  apply right_6
  field_simp [abs_of_nonneg, h_phi_gt_one.le]
  have h_final_dist_bound : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n : ℕ, |(f n : ℝ) * (((1 : ℝ) + Real.sqrt 5) / 2) - ((f n : ℝ) + (n : ℝ))| < (1 : ℝ) / 2
  refine' h_dist_bound.imp fun f hf => ⟨hf.1, fun n => _⟩
  refine lt_of_le_of_lt (hf.2 n) ?_
  rw [div_lt_iff] <;> nlinarith [Real.sqrt_pos.2 (show 0 < 5 by norm_num),
                      Real.sq_sqrt (show 0 ≤ 5 by positivity)]
  have h_target_is_int : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n, ∃ k : ℤ, (f n : ℝ) + (n : ℝ) = (k : ℝ)
  exact ⟨ fun n => ⌊↑n * ((1 + √5) / 2) + 1 / 2⌋₊ ,
        fun n => by simp , fun n => ⟨⌊↑n * ((1 + √5) / 2) + 1 / 2⌋₊ + n, by simp⟩ ⟩
  have h_floor_prop : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ (x : ℝ) (k : ℕ), |x - (k : ℝ)| < (1 : ℝ) / 2 → Nat.floor (x + (1 : ℝ) / 2) = k
  first |existsi fun n ↦ ⌊n * ((1 + Real.sqrt 5) / 2) + 1 / 2⌋₊|assumption
  refine ⟨by simp, fun x k h => ?_⟩
  rw [abs_sub_lt_iff, sub_lt_iff_lt_add', sub_lt_iff_lt_add'] at h
  rw [Nat.floor_eq_iff (by linarith)]
  exact ⟨by linarith, by linarith⟩
  have hf1_repeat : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ f 1 = 2
  convert hf1 <;> refine' ⟨_, funext fun n ↦ _⟩ <;> simp [abs_lt]
  have hf_strict_mono_repeat : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n, f n < f (n + 1)
  convert hf_strict_mono <;> norm_cast
  have h_ffn_eq_fn_add_n : ∃ f : ℕ → ℕ, (∀ n, f n = Nat.floor ((n : ℝ) * ((1 + Real.sqrt 5) / 2) + 1 / 2)) ∧ ∀ n, f (f n) = f n + n
  obtain ⟨g, hg_def, h_dist_bound⟩ := h_final_dist_bound
  refine ⟨g, hg_def, λ n ↦ ?_⟩
  set x := (g n : ℝ)
  specialize h_dist_bound n
  specialize @hg_def (g n)
  rw [hg_def, Nat.floor_eq_iff]
  constructor <;> push_cast <;> nlinarith [abs_lt.mp h_dist_bound]
  refine add_nonneg ?_ (by norm_num)
  positivity
  first |simp [*, abs_lt] at *|linarith
  rcases h_ffn_eq_fn_add_n with ⟨f, hyp, _⟩
  refine ⟨f, ?_⟩ <;> aesop
