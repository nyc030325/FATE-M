import Mathlib
import Aesop

open BigOperators Real Nat Topology Int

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

theorem imo_1966_p5 (x a : ℕ → ℝ) (h₀ : a 1 ≠ a 2) (h₁ : a 1 ≠ a 3) (h₂ : a 1 ≠ a 4)
  (h₃ : a 2 ≠ a 3) (h₄ : a 2 ≠ a 4) (h₅ : a 3 ≠ a 4) (h₆ : a 1 > a 2) (h₇ : a 2 > a 3)
  (h₈ : a 3 > a 4)
  (h₉ : abs (a 1 - a 2) * x 2 + abs (a 1 - a 3) * x 3 + abs (a 1 - a 4) * x 4 = 1)
  (h₁₀ : abs (a 2 - a 1) * x 1 + abs (a 2 - a 3) * x 3 + abs (a 2 - a 4) * x 4 = 1)
  (h₁₁ : abs (a 3 - a 1) * x 1 + abs (a 3 - a 2) * x 2 + abs (a 3 - a 4) * x 4 = 1)
  (h₁₂ : abs (a 4 - a 1) * x 1 + abs (a 4 - a 2) * x 2 + abs (a 4 - a 3) * x 3 = 1) :
  x 2 = 0 ∧ x 3 = 0 ∧ x 1 = 1 / abs (a 1 - a 4) ∧ x 4 = 1 / abs (a 1 - a 4) := by'

  suffices eq1 : (a 1 - a 2) * x 2 + (a 1 - a 3) * x 3 + (a 1 - a 4) * x 4 = (1 : ℝ)
  suffices eq2 : (a 1 - a 2) * x 1 + (a 2 - a 3) * x 3 + (a 2 - a 4) * x 4 = (1 : ℝ)
  suffices eq3 : (a 1 - a 3) * x 1 + (a 2 - a 3) * x 2 + (a 3 - a 4) * x 4 = (1 : ℝ)
  suffices eq4 : (a 1 - a 4) * x 1 + (a 2 - a 4) * x 2 + (a 3 - a 4) * x 3 = (1 : ℝ)
  suffices eq1_sub_eq2 : ((a 1 - a 2) * x 2 + (a 1 - a 3) * x 3 + (a 1 - a 4) * x 4) - ((a 1 - a 2) * x 1 + (a 2 - a 3) * x 3 + (a 2 - a 4) * x 4) = 0
  suffices eq1_sub_eq2_rearranged : (a 1 - a 2) * (-x 1 + x 2) + ((a 1 - a 3) - (a 2 - a 3)) * x 3 + ((a 1 - a 4) - (a 2 - a 4)) * x 4 = 0
  suffices eq1_sub_eq2_simplified : (a 1 - a 2) * (-x 1 + x 2) + (a 1 - a 2) * x 3 + (a 1 - a 2) * x 4 = 0
  suffices eq1_sub_eq2_factored : (a 1 - a 2) * (-x 1 + x 2 + x 3 + x 4) = 0
  suffices rel1 : -x 1 + x 2 + x 3 + x 4 = 0
  suffices rel1_rearranged : x 1 = x 2 + x 3 + x 4
  suffices eq3_sub_eq4 : ((a 1 - a 3) * x 1 + (a 2 - a 3) * x 2 + (a 3 - a 4) * x 4) - ((a 1 - a 4) * x 1 + (a 2 - a 4) * x 2 + (a 3 - a 4) * x 3) = 0
  suffices eq3_sub_eq4_rearranged : ((a 1 - a 3) - (a 1 - a 4)) * x 1 + ((a 2 - a 3) - (a 2 - a 4)) * x 2 - (a 3 - a 4) * x 3 + (a 3 - a 4) * x 4 = 0
  suffices eq3_sub_eq4_simplified : (a 4 - a 3) * x 1 + (a 4 - a 3) * x 2 - (a 3 - a 4) * x 3 + (a 3 - a 4) * x 4 = 0
  suffices eq3_sub_eq4_factored : (a 3 - a 4) * (-x 1 - x 2 - x 3 + x 4) = 0
  suffices rel2 : -x 1 - x 2 - x 3 + x 4 = 0
  suffices rel2_rearranged : x 4 = x 1 + x 2 + x 3
  suffices x2_plus_x3_zero : x 2 + x 3 = 0
  suffices x1_eq_x4 : x 1 = x 4
  suffices x3_eq_neg_x2 : x 3 = -x 2
  suffices eqI_base : (a 1 - a 2) * x 2 + (a 1 - a 3) * (-x 2) + (a 1 - a 4) * x 4 = (1 : ℝ)
  suffices eqI_rearranged : ((a 1 - a 2) - (a 1 - a 3)) * x 2 + (a 1 - a 4) * x 4 = (1 : ℝ)
  suffices eqI_simplified : (a 3 - a 2) * x 2 + (a 1 - a 4) * x 4 = (1 : ℝ)
  suffices eqI : (a 1 - a 4) * x 4 - (a 2 - a 3) * x 2 = (1 : ℝ)
  suffices eqII_base : (a 1 - a 3) * x 4 + (a 2 - a 3) * x 2 + (a 3 - a 4) * x 4 = (1 : ℝ)
  suffices eqII_rearranged : ((a 1 - a 3) + (a 3 - a 4)) * x 4 + (a 2 - a 3) * x 2 = (1 : ℝ)
  suffices eqII : (a 1 - a 4) * x 4 + (a 2 - a 3) * x 2 = (1 : ℝ)
  suffices add_eqI_eqII : ((a 1 - a 4) * x 4 - (a 2 - a 3) * x 2) + ((a 1 - a 4) * x 4 + (a 2 - a 3) * x 2) = (1 : ℝ) + (1 : ℝ)
  suffices add_eqI_eqII_simplified : (2 : ℝ) * (a 1 - a 4) * x 4 = (2 : ℝ)
  suffices x4_times_coeff : (a 1 - a 4) * x 4 = (1 : ℝ)
  suffices x4_val : x 4 = (1 : ℝ) / (a 1 - a 4)
  suffices sub_eqI_from_eqII : ((a 1 - a 4) * x 4 + (a 2 - a 3) * x 2) - ((a 1 - a 4) * x 4 - (a 2 - a 3) * x 2) = (1 : ℝ) - (1 : ℝ)
  suffices sub_eqI_from_eqII_simplified : (2 : ℝ) * (a 2 - a 3) * x 2 = 0
  suffices x2_val : x 2 = 0
  suffices x3_val : x 3 = 0
  suffices x1_val : x 1 = (1 : ℝ) / (a 1 - a 4)
  suffices abs_a1_a4_eq : |a 1 - a 4| = a 1 - a 4
  suffices x1_final : x 1 = (1 : ℝ) / |a 1 - a 4|
  suffices x4_final : x 4 = (1 : ℝ) / |a 1 - a 4|

  tauto
  simp [abs_a1_a4_eq, x4_val]
  rw [abs_a1_a4_eq, x1_val]
  apply abs_of_pos  <;> linarith [h₆, h₇,  h₈]
  rw [x1_eq_x4, x4_val]
  simp [x3_eq_neg_x2, x2_val]
  apply mul_left_cancel₀ (sub_ne_zero_of_ne <| ne_comm.mp h₃) <;> linarith [h₃]
  linarith
  linarith [eqI, eqII]
  rw [eq_div_iff, mul_comm] <;> linarith
  linarith [x1_eq_x4]
  linear_combination add_eqI_eqII
  simp only [eqI, eqII, add_left_inj]
  convert eqII_rearranged using 1 <;> ring<;>linarith
  linarith
  erw [← sub_eq_zero] at eqI
  have D1 := eq4
  simp [x1_eq_x4, x3_eq_neg_x2] at D1 <;> linarith
  linarith [h₄, h₃]
  convert eqI_rearranged using 1 <;> linarith
  linarith [eqI_base]
  simp [←eq1, x1_eq_x4, x3_eq_neg_x2]
  linarith [x2_plus_x3_zero]
  simp [rel1_rearranged, x2_plus_x3_zero]
  any_goals simp [sub_eq_iff_eq_add] at * ; linarith
  linarith [eq4]
  apply mul_left_cancel₀ (sub_ne_zero_of_ne <| h₅) <;> linarith
  convert eq3_sub_eq4_simplified using 1 <;> ring_nf
  rewrite [← eq3_sub_eq4_rearranged]
  ring_nf
  linarith
  linarith
  linarith
  simp_all [sub_eq_zero, add_eq_zero_iff_eq_neg]
  linarith [h₉, h₁₀]
  simp [sub_add] at eq1_sub_eq2_rearranged <;> linarith
  nlinarith [- x 1, x 2]
  linarith [eq1, eq2]
  first|nlinarith|simp [abs_of_pos, *] at *
  simp_all [_root_.abs_of_pos, _root_.abs_of_neg]
  try simp [abs_sub_comm, *] at *
  simp_all [abs_of_pos, mul_comm, mul_left_comm, mul_assoc]
  rw [abs_of_pos (by linarith : 0 < a 1 - a 3), abs_of_pos (by linarith : 0 < a 1 - a 4), abs_of_pos (by linarith : 0 < a 2 - a 4)] at *
  repeat assumption
  let eq3 := h₁₁
  rw [abs_of_neg (by linarith)] at eq3
  simp_all [ abs_of_pos, abs_of_neg]
  rw[abs_of_pos (by linarith: 0 < a 1 - a 2)] at h₉
  simp [abs_of_pos, *] at *
  simp_all [sub_eq_add_neg, abs_of_pos,abs_of_neg]
  rw [_root_.abs_of_pos (by linarith : 0 < a 2 + -a 4)] at h₁₀
  assumption<;>nlinarith
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)] at h₉ <;> linarith
