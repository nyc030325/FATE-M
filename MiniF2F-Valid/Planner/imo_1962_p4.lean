import Mathlib
import Aesop

open BigOperators Real Nat Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Lean Parser Elab Tactic

elab "focus' " tacs:tacticSeq1Indented : tactic => do
  match tacs.raw[0] with
  | .node _ _ args =>
    for tac in args do
      if tac[0].isMissing then continue
      focus (evalTactic tac)
  | _ => unreachable!

macro "by' " tacs:tacticSeq1Indented : term =>
  `(term| by focus' $tacs)

theorem imo_1962_p4 (S : Set ℝ)
    (h₀ : S = { x : ℝ | Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1 }) :
    S =
      { x : ℝ |
        ∃ m : ℤ,
          x = Real.pi / 2 + m * Real.pi ∨
            x = Real.pi / 4 + m * Real.pi / 2 ∨ x = Real.pi / 6 + m * Real.pi ∨ x = 5 * Real.pi / 6 + m * Real.pi } := by'

  suffices h_iff_def : ∀ (x : ℝ), x ∈ S ↔ Real.cos x ^ 2 + Real.cos (2 * x) ^ 2 + Real.cos (3 * x) ^ 2 = 1
  suffices h_pwr_reduc_x : ∀ (x : ℝ), Real.cos x ^ 2 = (1 + Real.cos (2 * x)) / (2 : ℝ)
  suffices h_pwr_reduc_2x : ∀ (x : ℝ), Real.cos (2 * x) ^ 2 = (1 + Real.cos (4 * x)) / (2 : ℝ)
  suffices h_pwr_reduc_3x : ∀ (x : ℝ), Real.cos (3 * x) ^ 2 = (1 + Real.cos (6 * x)) / (2 : ℝ)
  suffices h_iff_step1 : ∀ (x : ℝ), x ∈ S ↔ (1 + Real.cos (2 * x)) / (2 : ℝ) + (1 + Real.cos (4 * x)) / (2 : ℝ) + (1 + Real.cos (6 * x)) / (2 : ℝ) = 1
  suffices h_iff_step2 : ∀ (x : ℝ), x ∈ S ↔ 1 + Real.cos (2 * x) + 1 + Real.cos (4 * x) + 1 + Real.cos (6 * x) = 2
  suffices h_iff_step3 : ∀ (x : ℝ), x ∈ S ↔ Real.cos (2 * x) + Real.cos (4 * x) + Real.cos (6 * x) = -1
  suffices h_cos4x_in_2x : ∀ (y : ℝ), Real.cos (2 * y) = 2 * Real.cos y ^ 2 - 1
  suffices h_cos6x_in_2x : ∀ (y : ℝ), Real.cos (3 * y) = 4 * Real.cos y ^ 3 - 3 * Real.cos y
  suffices h_iff_step4 : ∀ (x : ℝ), x ∈ S ↔ Real.cos (2 * x) + (2 * Real.cos (2 * x) ^ 2 - 1) + (4 * Real.cos (2 * x) ^ 3 - 3 * Real.cos (2 * x)) = -1
  suffices h_iff_step5 : ∀ (x : ℝ), x ∈ S ↔ 4 * Real.cos (2 * x) ^ 3 + 2 * Real.cos (2 * x) ^ 2 - 2 * Real.cos (2 * x) - 1 = -1
  suffices h_iff_step6 : ∀ (x : ℝ), x ∈ S ↔ 4 * Real.cos (2 * x) ^ 3 + 2 * Real.cos (2 * x) ^ 2 - 2 * Real.cos (2 * x) = 0
  suffices h_iff_step7 : ∀ (x : ℝ), x ∈ S ↔ 2 * Real.cos (2 * x) * (2 * Real.cos (2 * x) ^ 2 + Real.cos (2 * x) - 1) = 0
  suffices h_poly_fact : ∀ (y : ℝ), 2 * y ^ 2 + y - 1 = (2 * y - 1) * (y + 1)
  suffices h_iff_step8 : ∀ (x : ℝ), x ∈ S ↔ Real.cos (2 * x) = 0 ∨ 2 * Real.cos (2 * x) ^ 2 + Real.cos (2 * x) - 1 = 0
  suffices h_iff_step9 : ∀ (x : ℝ), x ∈ S ↔ Real.cos (2 * x) = 0 ∨ (2 * Real.cos (2 * x) - 1) * (Real.cos (2 * x) + 1) = 0
  suffices h_iff_step10 : ∀ (x : ℝ), x ∈ S ↔ Real.cos (2 * x) = 0 ∨ Real.cos (2 * x) = (1 : ℝ) / 2 ∨ Real.cos (2 * x) = -1
  suffices h_cos2x_eq_half_iff_disjunction : ∀ (x : ℝ), Real.cos (2 * x) = 1 / 2 ↔ (∃ (m : ℤ), 2 * x = Real.pi / 3 + 2 * m * Real.pi) ∨ (∃ (m : ℤ), 2 * x = -Real.pi / 3 + 2 * m * Real.pi)
  suffices h_subcase1_iff : ∀ (x : ℝ), (∃ (m : ℤ), 2 * x = Real.pi / 3 + 2 * m * Real.pi) ↔ (∃ (m : ℤ), x = Real.pi / 6 + m * Real.pi)
  suffices h_subcase2_iff : ∀ (x : ℝ), (∃ (m : ℤ), 2 * x = -Real.pi / 3 + 2 * m * Real.pi) ↔ (∃ (m : ℤ), x = -Real.pi / 6 + m * Real.pi)
  suffices h_subcase2_form_equiv : ∀ (x : ℝ), (∃ (m : ℤ), x = -Real.pi / 6 + m * Real.pi) ↔ (∃ (m : ℤ), x = 5 * Real.pi / 6 + m * Real.pi)
  suffices h_sol_cos2x_eq_half : ∀ (x : ℝ), Real.cos (2 * x) = (1 : ℝ) / 2 ↔ ((∃ (m : ℤ), x = Real.pi / 6 + m * Real.pi) ∨ (∃ (m : ℤ), x = 5 * Real.pi / 6 + m * Real.pi))
  suffices h_sol_cos2x_eq_0 : ∀ (x : ℝ), Real.cos (2 * x) = 0 ↔ ∃ (m : ℤ), x = Real.pi / 4 + m * Real.pi / 2
  suffices h_sol_cos2x_eq_neg1 : ∀ (x : ℝ), Real.cos (2 * x) = -1 ↔ ∃ (m : ℤ), x = Real.pi / 2 + m * Real.pi
  suffices h_iff_final : ∀ (x : ℝ), x ∈ S ↔ (∃ (m : ℤ), x = Real.pi / 2 + m * Real.pi) ∨ (∃ (m : ℤ), x = Real.pi / 4 + m * Real.pi / 2) ∨ (∃ (m : ℤ), x = Real.pi / 6 + m * Real.pi) ∨ (∃ (m : ℤ), x = 5 * Real.pi / 6 + m * Real.pi)

  simp_rw [Set.ext_iff, h_iff_final]
  simp [Set.mem_setOf_eq, exists_or]
  intro x
  specialize h_iff_step10 x
  clear h_iff_def h_pwr_reduc_x  h_pwr_reduc_2x  h_pwr_reduc_3x h_iff_step1 h_iff_step2  h_iff_step3  h_iff_step4  h_iff_step5  h_iff_step6  h_iff_step7  h_poly_fact  h_iff_step8  h_iff_step9  h_cos2x_eq_half_iff_disjunction  h_subcase1_iff  h_subcase2_iff
  norm_num [Set.ext_iff, h₀] at * <;> aesop
  intro x
  rewrite [cos_eq_neg_one_iff]
  exact
    ⟨ fun h_sol_1 =>
          let lmk := h_sol_1
      Exists.elim lmk (fun k a_mComparable_k =>
            Exists.intro k (by linarith))
    , fun h_sol_2 =>
          let lmx := h_sol_2
      Exists.elim lmx (fun m a_mComparable_l =>
            Exists.intro m (by linarith)) ⟩
  intro x
  rw [cos_eq_zero_iff]
  constructor
  rintro ⟨k, h⟩
  use k
  (
    have : x = (2 * k + 1) * Real.pi / 4 := by linarith
    rw [this]
    ring
  )
  intro h
  rcases h with ⟨n, h⟩
  use n
  rw [h]
  ring
  intro x
  simpa [h_subcase1_iff, h_subcase2_iff, h_subcase2_form_equiv] using h_cos2x_eq_half_iff_disjunction x
  intro x
  constructor
  rintro ⟨n, hn⟩
  use n - 1
  simp only [hn, Int.cast_sub, Int.cast_one]
  ring_nf
  rintro ⟨k, hk⟩
  use k + 1
  simp [hk, mul_add] <;> ring
  intros x
  constructor
  intro hx
  rcases hx with ⟨n, hn⟩
  use n
  all_goals linarith [hn]
  intro h
  rcases h with ⟨m, h⟩     <;> use m         <;> linarith
  intro x
  any_goals
      simp only [two_mul, eq_comm]
      constructor <;> rintro ⟨m, h⟩
      all_goals
          refine ⟨m, ?_⟩
          linarith
  intros x<;>constructor<;>intro hcos
  rw [ ← cos_pi_div_three ] at hcos
  rw [ cos_eq_cos_iff] at  hcos
  rcases hcos with ⟨m, hcos⟩
  obtain hcos | hcos := hcos <;> [(left; use -m); (right; use m)] <;> ring_nf
  rcases m with m_abs | m_abs <;> field_simp at * <;> nlinarith
  cases m  <;> field_simp [Real.pi_ne_zero] at hcos ⊢  <;> nlinarith [Real.pi_nonneg]
  rcases hcos with (⟨m, hed⟩ | ⟨m, hed⟩) <;> rw [hed, cos_add] <;> simp [cos_two_mul] <;> ring
  simp [show ↑m * Real.pi * 2 = m * 2 * Real.pi from by ring] <;> aesop
  rw[mul_comm, sin_eq_zero_iff.2]
  simp [Real.cos_zero, mul_add, mul_assoc, mul_left_comm]
  use 2*m
  simp only [Int.cast_mul, Int.cast_ofNat]
  ring
  norm_num [show Real.pi * (-1 / 3 : ℝ) = -Real.pi / 3 by ring]
  field_simp [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  simp [show Real.pi * m * 2 = m * (2 * Real.pi) by ring, cos_eq_one_iff, sin_two_mul]
  simp [Real.sin_eq_zero_iff, mul_assoc, mul_left_comm]
  use 2 * m
  ring
    <;> simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    <;> ring_nf
  intros x <;> rw [h_iff_step9]
  field_simp [← mul_eq_mul_left_iff, ← sub_eq_zero]
  constructor <;> intro h <;> ring_nf at h ⊢ <;>
  nlinarith  [h]
  intro x
  nth_rw 1 [h_iff_step8]
  simp [h_poly_fact] <;> ring
    <;>aesop (add safe cos_sq)
  intro x <;> simp [h_poly_fact _, h_iff_step7 x, mul_eq_mul_left_iff, eq_comm]
  exact fun y_square => by ring
  try intro x; rw [h_iff_step6 x]; ring_nf
  intro x <;> specialize h_iff_step5 x <;> aesop
  try intro x; rw [h_iff_step4]; ring
  simp [ h_iff_def, h_cos4x_in_2x, h_cos6x_in_2x]
  exact fun x => ⟨fun E =>
    by linarith [E],
          fun E =>
    by nlinarith ⟩
  intro θ
  simp [cos_three_mul] at *
  exact fun y => cos_two_mul y <;> simp
  try intro x ; rw [h_iff_step2] ; norm_num ; constructor <;> intros H <;> linarith
  field_simp at h_iff_step1 <;>
  simp_all <;> ring
  simp [-Function.funext_iff]
  case _=>
      intro x
      rw [h_iff_def]
      simp_all
  exact fun a ↦ by rw [show (6 * a) = 2 * (3 * a) by ring, cos_two_mul]; ring
  intro θ
  on_goal 1 =>
    rw [show (4 * θ) = 2 * (2 * θ) by ring]
    simp [h_pwr_reduc_x]
  classical exact fun x => by rw_mod_cast [cos_sq]; ring
  simpa [Set.ext_iff, h₀] using by simp_all
