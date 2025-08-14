import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem aime_1991_p6 (r : ℝ) (h₀ : (∑ k in Finset.Icc (19 : ℕ) 91, Int.floor (r + k / 100)) = 546) :
  Int.floor (100 * r) = 743 := by

  have h_card_Icc : (Finset.Icc (19 : ℕ) 91).card = 73 := by
    first
    | norm_cast
    | rfl

  have h_r_decomp : r = ↑(Int.floor r) + Int.fract r := by
    rw [Int.fract] <;> norm_num <;> simp

  have h_fract_r_bounds : 0 ≤ Int.fract r ∧ Int.fract r < 1 := by
    constructor <;>simp [Int.fract_nonneg, Int.fract_lt_one]

  have h_term_rewrite : ∀ k : ℕ, Int.floor (r + (k : ℝ) / 100) = Int.floor r + Int.floor (Int.fract r + (k : ℝ) / 100) := by
    intros k
    have : r + ↑k/100 = ⌊r⌋ + (Int.fract r +  ↑k/100) := by linarith
    simp [ this ]

  have h_sum_rewrite : (∑ k in (Finset.Icc (19 : ℕ) 91), Int.floor (r + (k : ℝ) / 100)) = (∑ k in (Finset.Icc (19 : ℕ) 91), Int.floor r) + (∑ k in (Finset.Icc (19 : ℕ) 91), Int.floor (Int.fract r + (k : ℝ) / 100)) := by
    simp  [@Finset.sum_add_distrib,  h_term_rewrite ]

  have h_sum_const_part : (∑ k in (Finset.Icc (19 : ℕ) 91), Int.floor r) = 73 * Int.floor r := by
    simp [h_card_Icc,Finset.sum_const]

  have h_sum_rearranged : (73 : ℤ) * Int.floor r + (∑ k in (Finset.Icc (19 : ℕ) 91), Int.floor (Int.fract r + (k : ℝ) / 100)) = 546 := by
    linarith [h₀, h_sum_rewrite ]

  have h_term_upper_bound : ∀ k ∈ (Finset.Icc (19 : ℕ) 91), Int.fract r + (k : ℝ) / 100 < 2 := by
    intro k  h_k
    case _ =>
      nth_rw 1 [← add_zero (Int.fract r)]
      linarith [h_fract_r_bounds.2, show (k : ℝ) ≤ 91 by norm_cast; linarith [Finset.mem_Icc.mp h_k] ]

  have h_term_lower_bound : ∀ k ∈ (Finset.Icc (19 : ℕ) 91), 0 ≤ Int.fract r + (k : ℝ) / 100 := by
    intro k hk_Icc
    linarith [
      h_fract_r_bounds.1,
      (by exact (show (0 : ℝ) ≤ (k : ℝ) / (100 : ℝ) by positivity))
    ]

  have h_floor_term_is_0_or_1 : ∀ k ∈ (Finset.Icc (19 : ℕ) 91), Int.floor (Int.fract r + (k : ℝ) / 100) = 0 ∨ Int.floor (Int.fract r + (k : ℝ) / 100) = 1 := by
    intro k h_valid
    specialize  h_term_upper_bound k  h_valid
    apply or_iff_not_imp_left.2
    intro h_nz
    have h_chain := Int.floor_le (Int.fract r + ↑k / 100 )
    apply Int.floor_eq_iff.2 <;> norm_cast at* <;> aesop

  have h_S_le_73 : (∑ k in (Finset.Icc (19 : ℕ) 91), Int.floor (Int.fract r + (k : ℝ) / 100)) ≤ 73 := by
    have: (Finset.Icc 19 91).card = 73 := by simp [h_card_Icc]
    set S := Finset.Icc 19 91
    replace h_floor_term_is_0_or_1  : ∀ k ∈ S , ⌊Int.fract r +↑k/100⌋ ≤  1
    case _ =>
      intro k h₁
      specialize h_floor_term_is_0_or_1 k h₁
      omega
    refine' Finset.sum_le_sum (fun k hk_S ↦ h_floor_term_is_0_or_1 k hk_S) |>.trans (by simp [this])

  have h_S_ge_0 : 0 ≤ (∑ k in (Finset.Icc (19 : ℕ) 91), Int.floor (Int.fract r + (k : ℝ) / 100)) := by
    exact Finset.sum_nonneg fun k hhk =>
      Int.floor_nonneg.mpr <| h_term_lower_bound k hhk

  have h_floor_r_mul_le_546 : (73 : ℤ) * Int.floor r ≤ 546 := by
    linarith [h_sum_rearranged]

  have h_floor_r_mul_ge_473 : 473 ≤ (73 : ℤ) * Int.floor r := by
    first | linarith | apply le_of_not_lt

  have h_floor_r_eq_7 : Int.floor r = 7 := by
    focus all_goals  (by_contra; omega)

  have h_sum_fract_val : ∑ k in (Finset.Icc 19 91 : Finset ℕ), Int.floor (Int.fract r + ↑k / 100) = 35 := by
    nlinarith[h_sum_rearranged,h_floor_r_eq_7]

  have h_term_monotonic : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → Int.floor (Int.fract r + ↑k₁ / 100) ≤ Int.floor (Int.fract r + ↑k₂ / 100) := by
    intro a b hab  <;>  gcongr

  have h_floor_is_0_up_to_57 : (Int.floor (Int.fract r + 57 / 100) = 0) → (∀ k ∈ (Finset.Icc (19 : ℕ) 57), Int.floor (Int.fract r + (k : ℝ) / 100) = 0) := by
    intro h₅₇ k h_card
    rw [Finset.mem_Icc] at h_card
    have  : (k : ℝ) ≤ 57 := by exact_mod_cast h_card.right
    replace this : (k : ℝ) / 100 ≤  57 / 100 := by linarith
    replace h₅₇  : Int.fract r + (57 : ℝ) / 100 < 1
    contrapose! h_term_upper_bound
    exists 58 <;> norm_num [Finset.mem_Icc]
    contrapose h₅₇
    simp [Int.floor_eq_iff, h_term_lower_bound ,h_term_upper_bound]
    have h₀     := h_fract_r_bounds.1
    apply Int.floor_eq_iff.mpr <;> (norm_num at *) <;> try linarith
    next =>
      refine ⟨by linarith [h_term_lower_bound k (by omega) (by omega)], by linarith [h₅₇]⟩

  have h_sum_split_for_le_34 : (∑ k in (Finset.Icc 19 91 : Finset ℕ), Int.floor (Int.fract r + ↑k / 100)) = (∑ k in (Finset.Icc 19 57 : Finset ℕ), Int.floor (Int.fract r + ↑k / 100)) + (∑ k in (Finset.Icc 58 91 : Finset ℕ), Int.floor (Int.fract r + ↑k / 100)) := by
    symm  at *
    rw [← Finset.sum_union] <;> (try rw [Finset.Icc_union_Icc_eq_Icc]) <;> norm_cast

  have h_sum_part1_is_0_1 : (∀ k ∈ (Finset.Icc (19 : ℕ) 57), Int.floor (Int.fract r + (k : ℝ) / 100) = 0) → (∑ k in (Finset.Icc 19 57 : Finset ℕ), Int.floor (Int.fract r + ↑k / 100)) = 0 := by
    intro h_pred_all_zero
    exact Finset.sum_eq_zero
            (fun k hk ↦ h_pred_all_zero k hk)

  have h_sum_part1_is_0_2 : (Int.floor (Int.fract r + 57 / 100) = 0) → (∑ k in (Finset.Icc 19 57 : Finset ℕ), Int.floor (Int.fract r + ↑k / 100)) = 0 := by
    exact fun a ↦ h_sum_part1_is_0_1 <| h_floor_is_0_up_to_57 a

  have h_term_le_1_for_part2 : ∀ k ∈ (Finset.Icc (58 : ℕ) 91), Int.floor (Int.fract r + ↑k / 100) ≤ 1 := by
    intro k le_58_91
    set n := ⌊Int.fract r + (k : ℝ)/100⌋
    have : n = 0 ∨ n = 1
    apply h_floor_term_is_0_or_1
    rw [Finset.mem_Icc] at * <;>  omega
    cases this <;> simp [*] <;> linarith

  have h_card_Icc_58_91 : (Finset.Icc (58 : ℕ) 91).card = 34 := by
    repeat' {  rfl  }

  have h_sum_part2_le_34 : (∑ k in (Finset.Icc 58 91 : Finset ℕ), Int.floor (Int.fract r + ↑k / 100)) ≤ 34 := by
    apply le_trans (Finset.sum_le_sum (fun k hk => h_term_le_1_for_part2 k hk) )
    rw[Finset.sum_const] <;> norm_cast <;> nlinarith

  have h_sum_le_34_if_floor_57_is_0 : (Int.floor (Int.fract r + 57 / 100) = 0) → (∑ k in (Finset.Icc 19 91 : Finset ℕ), Int.floor (Int.fract r + ↑k / 100)) ≤ 34 := by
    intro this  <;> linarith [h_sum_split_for_le_34, h_sum_part1_is_0_2 this , h_sum_part2_le_34]

  have h_floor_57_ne_0 : Int.floor (Int.fract r + 57 / 100) ≠ 0 := by
    on_goal 1 =>
      have := h_sum_fract_val
      omega

  have h_floor_at_57_is_1 : Int.floor (Int.fract r + (57 : ℝ) / 100) = 1 := by
    have h_floor_term_possible_values:= h_floor_term_is_0_or_1 57
                                                (by exact_mod_cast (by decide))
      <;> tauto

  have h_floor_ge_1_from_56 : (Int.floor (Int.fract r + 56 / 100) = 1) → (∀ k ∈ (Finset.Icc (56 : ℕ) 91), Int.floor (Int.fract r + (k : ℝ) / 100) ≥ 1) := by
    refine' fun h_ge1 k hin => _
    have := h_term_monotonic 56 k (by  linarith [Finset.mem_Icc.mp hin])
    norm_cast at * <;> linarith [this, h_ge1]

  have h_sum_split_for_ge_36 : (∑ k in (Finset.Icc 19 91 : Finset ℕ), Int.floor (Int.fract r + ↑k / 100)) = (∑ k in (Finset.Icc 19 55 : Finset ℕ), Int.floor (Int.fract r + ↑k / 100)) + (∑ k in (Finset.Icc 56 91 : Finset ℕ), Int.floor (Int.fract r + ↑k / 100)) := by
    apply Eq.symm
    have h1 : (Finset.Icc 19 55).card = 37 := rfl
    rw [← Finset.sum_union] <;> try (first | rfl | decide)

  have h_sum_part1_ge_0 : 0 ≤ (∑ k in (Finset.Icc 19 55 : Finset ℕ), Int.floor (Int.fract r + ↑k / 100)) := by
    try apply Finset.sum_nonneg
    intro i  hi
    apply Int.floor_nonneg.mpr
    exact h_term_lower_bound i ((Finset.mem_Icc).mpr  ⟨by linarith [(Finset.mem_Icc.mp hi)], by linarith [(Finset.mem_Icc.mp hi)]⟩)

  have h_sum_part2_ge_36_1 : (∀ k ∈ (Finset.Icc (56 : ℕ) 91), Int.floor (Int.fract r + (k : ℝ) / 100) ≥ 1) → (∑ k in (Finset.Icc 56 91 : Finset ℕ), Int.floor (Int.fract r + ↑k / 100)) ≥ 36 := by
    have  h_card_Icc_56_91  : (Finset.Icc 56 91).card = 36 := by rfl
    intro h_sum_part2_ge_1
    have h_sum_part2_has_least_value :=
      Finset.sum_le_sum h_sum_part2_ge_1
    simp [Finset.sum_const, h_card_Icc_56_91, Nat.cast_ofNat, ← Finset.card_eq_sum_ones] at * <;>linarith

  have h_sum_part2_ge_36_2 : (Int.floor (Int.fract r + 56 / 100) = 1) → (∑ k in (Finset.Icc 56 91 : Finset ℕ), Int.floor (Int.fract r + ↑k / 100)) ≥ 36 := by
    exact fun a ↦ h_sum_part2_ge_36_1 (h_floor_ge_1_from_56 a)

  have h_sum_ge_36_if_floor_56_is_1 : (Int.floor (Int.fract r + 56 / 100) = 1) → (∑ k in (Finset.Icc 19 91 : Finset ℕ), Int.floor (Int.fract r + ↑k / 100)) ≥ 36 := by
    case _ =>
      intro h
      have hcard:= h_card_Icc
      linarith[h_sum_split_for_ge_36, h_sum_part2_ge_36_2  h]

  have h_floor_56_ne_1 : Int.floor (Int.fract r + 56 / 100) ≠ 1 := by
    contrapose!  h_sum_fract_val
    any_goals linarith [h_sum_ge_36_if_floor_56_is_1 h_sum_fract_val]

  have h_floor_at_56_is_0 : Int.floor (Int.fract r + (56 : ℝ) / 100) = 0 := by
    have := h_floor_term_is_0_or_1 (56 : ℕ)  <;> norm_num at * <;> aesop

  have h_lt_one_from_56 : Int.fract r + (56 : ℝ) / 100 < 1 := by
    have h₂  : Int.fract r < 1 := h_fract_r_bounds.2
    norm_num  at *  <;> try linarith

  have h_ge_one_from_57 : 1 ≤ Int.fract r + (57 : ℝ) / 100 := by
    by_contra h_le_1
    simp [Int.floor_eq_iff, h_le_1, h_lt_one_from_56, Int.fract_nonneg] at *

  have h_fract_r_lt_0_44 : Int.fract r < (44 : ℝ) / 100 := by
    by_contra h                         <;> try linarith

  have h_fract_r_ge_0_43 : (43 : ℝ) / 100 ≤ Int.fract r := by
    norm_num [h_floor_at_56_is_0, h_floor_at_57_is_1] at *
              <;> linarith

  have h_100r_expanded : 100 * r = 700 + 100 * Int.fract r := by
    rw [h_r_decomp] <;> ring <;> simp [h_floor_r_eq_7 ] <;> linarith

  have h_floor_100r_rewrite : Int.floor (100 * r) = 700 + Int.floor (100 * Int.fract r) := by
    simp [h_100r_expanded, Int.floor_add_int]

  have h_100_fract_r_bounds : 43 ≤ 100 * Int.fract r ∧ 100 * Int.fract r < 44 := by
    repeat' constructor <;> norm_num <;> nlinarith [Int.fract_nonneg r]

  have h_floor_100_fract_r_eq_43 : Int.floor (100 * Int.fract r) = 43 := by
    (
        rw [Int.floor_eq_iff] <;> norm_cast
              )

  have h_final_sum : Int.floor (100 * r) = 700 + 43 := by
    rw [h_floor_100r_rewrite,  h_floor_100_fract_r_eq_43]

  linarith []
