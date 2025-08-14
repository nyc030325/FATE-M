import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem imo_1966_p5 (x a : ℕ → ℝ) (h₀ : a 1 ≠ a 2) (h₁ : a 1 ≠ a 3) (h₂ : a 1 ≠ a 4)
  (h₃ : a 2 ≠ a 3) (h₄ : a 2 ≠ a 4) (h₅ : a 3 ≠ a 4) (h₆ : a 1 > a 2) (h₇ : a 2 > a 3)
  (h₈ : a 3 > a 4)
  (h₉ : abs (a 1 - a 2) * x 2 + abs (a 1 - a 3) * x 3 + abs (a 1 - a 4) * x 4 = 1)
  (h₁₀ : abs (a 2 - a 1) * x 1 + abs (a 2 - a 3) * x 3 + abs (a 2 - a 4) * x 4 = 1)
  (h₁₁ : abs (a 3 - a 1) * x 1 + abs (a 3 - a 2) * x 2 + abs (a 3 - a 4) * x 4 = 1)
  (h₁₂ : abs (a 4 - a 1) * x 1 + abs (a 4 - a 2) * x 2 + abs (a 4 - a 3) * x 3 = 1) :
  x 2 = 0 ∧ x 3 = 0 ∧ x 1 = 1 / abs (a 1 - a 4) ∧ x 4 = 1 / abs (a 1 - a 4) := by

  have eq1 : (a 1 - a 2) * x 2 + (a 1 - a 3) * x 3 + (a 1 - a 4) * x 4 = (1 : ℝ) := by
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)] at h₉ <;> linarith

  have eq2 : (a 1 - a 2) * x 1 + (a 2 - a 3) * x 3 + (a 2 - a 4) * x 4 = (1 : ℝ) := by
    rw[abs_of_pos (by linarith: 0 < a 1 - a 2)] at h₉
    simp [abs_of_pos, *] at *
    simp_all [sub_eq_add_neg, abs_of_pos,abs_of_neg]
    rw [_root_.abs_of_pos (by linarith : 0 < a 2 + -a 4)] at h₁₀
    assumption<;>nlinarith

  have eq3 : (a 1 - a 3) * x 1 + (a 2 - a 3) * x 2 + (a 3 - a 4) * x 4 = (1 : ℝ) := by
    let eq3 := h₁₁
    rw [abs_of_neg (by linarith)] at eq3
    simp_all [ abs_of_pos, abs_of_neg]

  have eq4 : (a 1 - a 4) * x 1 + (a 2 - a 4) * x 2 + (a 3 - a 4) * x 3 = (1 : ℝ) := by
    first|nlinarith|simp [abs_of_pos, *] at *
    simp_all [_root_.abs_of_pos, _root_.abs_of_neg]
    try simp [abs_sub_comm, *] at *
    simp_all [abs_of_pos, mul_comm, mul_left_comm, mul_assoc]
    rw [abs_of_pos (by linarith : 0 < a 1 - a 3), abs_of_pos (by linarith : 0 < a 1 - a 4), abs_of_pos (by linarith : 0 < a 2 - a 4)] at *
    repeat assumption

  have eq1_sub_eq2 : ((a 1 - a 2) * x 2 + (a 1 - a 3) * x 3 + (a 1 - a 4) * x 4) - ((a 1 - a 2) * x 1 + (a 2 - a 3) * x 3 + (a 2 - a 4) * x 4) = 0 := by
    linarith [eq1, eq2]

  have eq1_sub_eq2_rearranged : (a 1 - a 2) * (-x 1 + x 2) + ((a 1 - a 3) - (a 2 - a 3)) * x 3 + ((a 1 - a 4) - (a 2 - a 4)) * x 4 = 0 := by
    nlinarith [- x 1, x 2]

  have eq1_sub_eq2_simplified : (a 1 - a 2) * (-x 1 + x 2) + (a 1 - a 2) * x 3 + (a 1 - a 2) * x 4 = 0 := by
    simp [sub_add] at eq1_sub_eq2_rearranged <;> linarith

  have eq1_sub_eq2_factored : (a 1 - a 2) * (-x 1 + x 2 + x 3 + x 4) = 0 := by
    linarith [h₉, h₁₀]

  have rel1 : -x 1 + x 2 + x 3 + x 4 = 0 := by
    simp_all [sub_eq_zero, add_eq_zero_iff_eq_neg]

  have rel1_rearranged : x 1 = x 2 + x 3 + x 4 := by
    linarith

  have eq3_sub_eq4 : ((a 1 - a 3) * x 1 + (a 2 - a 3) * x 2 + (a 3 - a 4) * x 4) - ((a 1 - a 4) * x 1 + (a 2 - a 4) * x 2 + (a 3 - a 4) * x 3) = 0 := by
    linarith

  have eq3_sub_eq4_rearranged : ((a 1 - a 3) - (a 1 - a 4)) * x 1 + ((a 2 - a 3) - (a 2 - a 4)) * x 2 - (a 3 - a 4) * x 3 + (a 3 - a 4) * x 4 = 0 := by
    linarith

  have eq3_sub_eq4_simplified : (a 4 - a 3) * x 1 + (a 4 - a 3) * x 2 - (a 3 - a 4) * x 3 + (a 3 - a 4) * x 4 = 0 := by
    rewrite [← eq3_sub_eq4_rearranged]
    ring_nf

  have eq3_sub_eq4_factored : (a 3 - a 4) * (-x 1 - x 2 - x 3 + x 4) = 0 := by
    convert eq3_sub_eq4_simplified using 1 <;> ring_nf

  have rel2 : -x 1 - x 2 - x 3 + x 4 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero_of_ne <| h₅) <;> linarith

  have rel2_rearranged : x 4 = x 1 + x 2 + x 3 := by
    linarith [eq4]

  have x2_plus_x3_zero : x 2 + x 3 = 0 := by
    any_goals simp [sub_eq_iff_eq_add] at * ; linarith

  have x1_eq_x4 : x 1 = x 4 := by
    simp [rel1_rearranged, x2_plus_x3_zero]

  have x3_eq_neg_x2 : x 3 = -x 2 := by
    linarith [x2_plus_x3_zero]

  have eqI_base : (a 1 - a 2) * x 2 + (a 1 - a 3) * (-x 2) + (a 1 - a 4) * x 4 = (1 : ℝ) := by
    simp [←eq1, x1_eq_x4, x3_eq_neg_x2]

  have eqI_rearranged : ((a 1 - a 2) - (a 1 - a 3)) * x 2 + (a 1 - a 4) * x 4 = (1 : ℝ) := by
    linarith [eqI_base]

  have eqI_simplified : (a 3 - a 2) * x 2 + (a 1 - a 4) * x 4 = (1 : ℝ) := by
    convert eqI_rearranged using 1 <;> linarith

  have eqI : (a 1 - a 4) * x 4 - (a 2 - a 3) * x 2 = (1 : ℝ) := by
    linarith [h₄, h₃]

  have eqII_base : (a 1 - a 3) * x 4 + (a 2 - a 3) * x 2 + (a 3 - a 4) * x 4 = (1 : ℝ) := by
    erw [← sub_eq_zero] at eqI
    have D1 := eq4
    simp [x1_eq_x4, x3_eq_neg_x2] at D1 <;> linarith

  have eqII_rearranged : ((a 1 - a 3) + (a 3 - a 4)) * x 4 + (a 2 - a 3) * x 2 = (1 : ℝ) := by
    linarith

  have eqII : (a 1 - a 4) * x 4 + (a 2 - a 3) * x 2 = (1 : ℝ) := by
    convert eqII_rearranged using 1 <;> ring<;>linarith

  have add_eqI_eqII : ((a 1 - a 4) * x 4 - (a 2 - a 3) * x 2) + ((a 1 - a 4) * x 4 + (a 2 - a 3) * x 2) = (1 : ℝ) + (1 : ℝ) := by
    simp only [eqI, eqII, add_left_inj]

  have add_eqI_eqII_simplified : (2 : ℝ) * (a 1 - a 4) * x 4 = (2 : ℝ) := by
    linear_combination add_eqI_eqII

  have x4_times_coeff : (a 1 - a 4) * x 4 = (1 : ℝ) := by
    linarith [x1_eq_x4]

  have x4_val : x 4 = (1 : ℝ) / (a 1 - a 4) := by
    rw [eq_div_iff, mul_comm] <;> linarith

  have sub_eqI_from_eqII : ((a 1 - a 4) * x 4 + (a 2 - a 3) * x 2) - ((a 1 - a 4) * x 4 - (a 2 - a 3) * x 2) = (1 : ℝ) - (1 : ℝ) := by
    linarith [eqI, eqII]

  have sub_eqI_from_eqII_simplified : (2 : ℝ) * (a 2 - a 3) * x 2 = 0 := by
    linarith

  have x2_val : x 2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero_of_ne <| ne_comm.mp h₃) <;> linarith [h₃]

  have x3_val : x 3 = 0 := by
    simp [x3_eq_neg_x2, x2_val]

  have x1_val : x 1 = (1 : ℝ) / (a 1 - a 4) := by
    rw [x1_eq_x4, x4_val]

  have abs_a1_a4_eq : |a 1 - a 4| = a 1 - a 4 := by
    apply abs_of_pos  <;> linarith [h₆, h₇,  h₈]

  have x1_final : x 1 = (1 : ℝ) / |a 1 - a 4| := by
    rw [abs_a1_a4_eq, x1_val]

  have x4_final : x 4 = (1 : ℝ) / |a 1 - a 4| := by
    simp [abs_a1_a4_eq, x4_val]

  tauto
