import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem aime_1994_p4 (n : ℕ) (h : 0 < n)
  (h₀ : (∑ k in Finset.Icc 1 n, Int.floor (Real.logb 2 k)) = 1994) : n = 312 := by

  have h_floor_log_iff_ineq : ∀ (m k : ℕ), (⌊Real.logb 2 (k : ℝ)⌋ = m) ↔ (↑m ≤ Real.logb 2 (k : ℝ) ∧ Real.logb 2 (k : ℝ) < ↑m + 1) := by
    first
    | intros; simp [Int.floor_eq_iff]
    | done

  have h_log_ineq_iff_pow_ineq : ∀ (m : ℕ) (k : ℝ), 0 < k → ((↑m ≤ Real.logb 2 k ∧ Real.logb 2 k < ↑m + 1) ↔ (2 ^ m ≤ k ∧ k < 2 ^ (m + 1))) := by
    intro m k k_pos
    rw [le_logb_iff_rpow_le, logb_lt_iff_lt_rpow] <;> norm_cast <;> simp [pow_add, pow_one] <;> norm_cast at * <;> ring

  have h_log_prop : ∀ (m k : ℕ), 0 < k → ((⌊Real.logb 2 (k : ℝ)⌋ = m) ↔ (2 ^ m ≤ k ∧ k < 2 ^ (m + 1))) := by
    intro m k hk_pos
    simp [h_floor_log_iff_ineq, h_log_ineq_iff_pow_ineq m (↑k) <| by simp [hk_pos]]
    exact
      ⟨fun h => ⟨(by exact_mod_cast h.1), (by exact_mod_cast h.2)⟩,
      fun h => ⟨(by exact_mod_cast h.1), (by exact_mod_cast h.2)⟩⟩

  have h_summand_is_m : ∀ (m k : ℕ), k ∈ (Finset.Icc (2^m) (2^(m+1) - 1) : Finset ℕ) → ⌊Real.logb 2 (k : ℝ)⌋ = m := by
    simp [Nat.Ico_succ_singleton, h_floor_log_iff_ineq, h_log_ineq_iff_pow_ineq, h_log_prop]
    intro m k h_pow_le h_pow_sub
    simp [logb]
    rw[div_eq_inv_mul]
    constructor <;> field_simp [←Real.log_div_log]
    rewrite [le_div_iff] <;> norm_cast
    nth_rewrite 1 [← Real.log_rpow]
    gcongr
    norm_cast
    norm_num
    exact Real.log_pos (by norm_num)
    rw [div_lt_iff (Real.log_pos (by norm_num))] <;>norm_cast
    rw [← Real.log_rpow (by norm_num), Nat.cast_succ]
    gcongr
    norm_num
    have two_pow_pos : 0 < (2:ℕ)^(m : ℕ) := by apply pow_pos; linarith
    linarith only [two_pow_pos,h_pow_le ]
    have  : (k : ℝ) < 2 ^ (m + 1)
    first | norm_cast | rw [← add_zero (2 ^ _), ← Nat.cast_one]
    conv at h_pow_sub => rhs; rw [← add_tsub_cancel_left (2 ^ (m + 1)) 1]
    aesop (add simp pow_succ)
    have h_n_eq : (2 ^ m * 2 - 1) + 1 = 2 ^ m * 2
    rw [Nat.sub_add_cancel]
    linarith [pow_pos (by norm_num : 0 < 2) m]
    calc
      k ≤ 2 ^ m * 2 -1 := h_pow_sub
      _ < 2 ^ m * 2 - 1 + 1 := (Nat.lt_succ_self _)
      _ = 2 ^ m * 2 := h_n_eq
    norm_cast at this⊢

  have h_card_block : ∀ (m : ℕ), (Finset.Icc (2^m) (2^(m+1) - 1) : Finset ℕ).card = 2^m := by
    intros m<;> simp [Finset.card_map]
    zify [pow_succ, mul_two, mul_comm, mul_left_comm]
    induction m <;>
      norm_cast at * <;>
      ring_nf
    first | omega | revert h₀

  have h_sum_over_block : ∀ (m : ℕ), ∑ k in (Finset.Icc (2^m) (2^(m+1) - 1) : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋ = m * 2^m := by
    intro m_target
    rw [Finset.sum_congr rfl (h_summand_is_m m_target)] <;>
    simp [h_card_block,mul_comm]

  have h_sum_T_decomp : ∀ (M : ℕ), 0 < M → (∑ k in (Finset.Icc 1 (2^M - 1) : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) = ∑ m in (Finset.range M), ∑ k in (Finset.Icc (2^m) (2^(m+1) - 1) : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋ := by
    intro M hM
    rw [Finset.sum_range]
    rw [Finset.sum_sigma']
    simp_rw [Finset.sum_sigma]
    simp_rw [Finset.sum_sigma']
    rw [Finset.sum_sigma]
    clear hM
    induction' M with m ih
    simp
    try rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.coe_castSucc]
    have h_union : Finset.Icc 1 ((2 : ℕ) ^ (m + 1) - 1)  = Finset.Icc 1 ((2 : ℕ) ^ m - 1) ∪ Finset.Icc ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1) - 1)
    ext x
    constructor <;> simp [Nat.Ico_succ_right]
    intro hx hx' <;>omega
    intro h_range_x
    cases' h_range_x with left_range right_range
    refine' ⟨left_range.1, _⟩
    calc
      x ≤ 2 ^ m - 1 := by exact_mod_cast left_range.2
      _ ≤ 2 ^ (m + 1) - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_of_le_right (by norm_num) (by aesop)) _
    have h_pow_pos : 0 < 2^m := pow_pos (by norm_num) m
    first | omega | constructor <;> linarith
    rw [h_union, Finset.sum_union, ih]
    simp [h_sum_over_block]
    rw [Finset.disjoint_iff_ne]
    intro a ha b  hb heq
    rw [heq] at ha
    cases m <;> rw [Finset.mem_Icc] at * <;> omega

  have h_sum_T_as_sum_mul_pow : ∀ (M : ℕ), 0 < M → (∑ k in (Finset.Icc 1 (2^M - 1) : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) = ∑ m in (Finset.range M), m * 2^m := by
    simp [h_sum_T_decomp, h_sum_over_block]
    simpa [h_sum_over_block] using h_sum_T_decomp

  have h_sum_id_mul_pow_two_formula : ∀ (M : ℕ), M ≥ 2 → (∑ m in (Finset.range M), m * 2^m) = (M - 2) * 2^M + 2 := by
    intro M h_base
    induction' h_base with b hb ih <;> simp [Finset.sum_range_succ, *] at *
    cases b<;> simp [Nat.pow_succ]<;> ring
    cases hb <;> simp [mul_assoc] <;> ring
    cases ‹Nat.le 2 _› <;> aesop
    ring

  have h_sum_T_closed_form : ∀ (M : ℕ), M ≥ 2 → (∑ k in (Finset.Icc 1 (2^M - 1) : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) = (M - 2) * 2^M + 2 := by
    intro M hM
    simp_rw [h_sum_T_as_sum_mul_pow M (by linarith), h_sum_id_mul_pow_two_formula M hM]
    norm_cast at hM ⊢

  have h_sum_at_255 : (∑ k in (Finset.Icc 1 255 : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) = (∑ k in (Finset.Icc 1 (2^8 - 1) : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) := by
    congr

  have h_sum_at_255_val : (∑ k in (Finset.Icc 1 (2^8 - 1) : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) = (8 - 2) * 2^8 + 2 := by
    convert h_sum_T_closed_form 8 (by linarith) using 4 <;> norm_num

  have h_calc_sum_255_1 : (8 - 2) * 2^8 + 2 = 1538 := by
    norm_cast  <;> norm_num1

  have h_sum_1_to_255_is_1538 : (∑ k in (Finset.Icc 1 255 : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) = 1538 := by
    rw [h_sum_at_255, h_sum_at_255_val] <;> try convert h_calc_sum_255_1 <;> omega

  have h_sum_at_511 : (∑ k in (Finset.Icc 1 511 : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) = (∑ k in (Finset.Icc 1 (2^9 - 1) : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) := by
    congr!

  have h_sum_at_511_val : (∑ k in (Finset.Icc 1 (2^9 - 1) : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) = (9 - 2) * 2^9 + 2 := by
    rw [h_sum_T_closed_form] <;> norm_num

  have h_calc_sum_511_1 : (9 - 2) * 2^9 + 2 = 3586 := by
    calc _  =  (9 - 2) * 2 ^ 9 + 2 := by norm_cast
        _  =  _ := by omega

  have h_sum_1_to_511_is_3586 : (∑ k in (Finset.Icc 1 511 : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) = 3586 := by
    rw [h_sum_at_511]
    simp_all[Finset.sum_range_succ]

  have h_S_mono : Monotone (fun n' : ℕ => ∑ k in (Finset.Icc 1 n' : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    by_cases p : n = 0 <;> simp [Finset.sum_Icc_succ_top, p]
    apply Int.floor_nonneg.mpr
    apply Real.logb_nonneg <;> try linarith []

  have h_n_gt_255 : n > 255 := by
    by_contra h_n_le_255
    rw [not_lt] at h_n_le_255
    all_goals
      have h_le_T_at_255: (∑ k ∈ Finset.Icc 1 n, ⌊logb 2 k⌋) ≤ 1538 := by
        apply h_S_mono h_n_le_255 |>.trans h_sum_1_to_255_is_1538.le
        all_goals aesop
    rw [h₀] at h_le_T_at_255
    linarith!

  have h_n_lt_511 : n < 511 := by
    by_contra h_n_ge_511
    push_neg at h_n_ge_511 <;>
    specialize h_sum_1_to_511_is_3586 <;>
    linarith [h_S_mono h_n_gt_255.le, h_S_mono (show (511 : ℕ) ≤ n from by omega)]

  have h_n_ge_256 : 256 ≤ n := by
    exact h_n_gt_255

  have h_n_bounds : 2^8 ≤ n ∧ n < 2^9 := by
    constructor <;> any_goals (norm_num at *) <;>
    linarith

  have h_floor_n_is_8 : ⌊Real.logb 2 (n : ℝ)⌋ = 8 := by
    have h_log_prop_mod := h_log_prop 8 n
    simp_all [Nat.floor_eq_iff]

  have h_sum_split : ∑ k in (Finset.Icc 1 n : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋ = (∑ k in (Finset.Icc 1 255 : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) + (∑ k in (Finset.Icc 256 n : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) := by
    have this_concat  : Finset.Icc 1 n = Finset.Icc 1 255 ∪ Finset.Icc 256 n
    ext u
    rw [Finset.mem_Icc, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    any_goals
      omega
    rw [this_concat]
    apply Finset.sum_union
    apply Finset.disjoint_left.2
    intro a ha₁
    simp only [Finset.mem_Icc] at *
    omega

  have h_sum_part1 : (∑ k in (Finset.Icc 1 255 : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) = 1538 := by
    exact h_sum_1_to_255_is_1538

  have h_summand_part2 : ∀ k ∈ (Finset.Icc 256 n : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋ = 8 := by
    intro k h_mem_range
    simp [Finset.mem_Icc] at *
    apply h_summand_is_m 8 k <;>
        norm_cast at h_mem_range ⊢ <;> omega

  have h_card_part2 : (Finset.Icc 256 n : Finset ℕ).card = n - 256 + 1 := by
    simp
    valid

  have h_sum_part2 : (∑ k in (Finset.Icc 256 n : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) = (n - 256 + 1) * 8 := by
    rw [Finset.sum_congr rfl h_summand_part2]<;> simp[h_summand_is_m, h_card_part2]
    norm_cast

  have h_sum_formula_for_n : (∑ k in (Finset.Icc 1 n : Finset ℕ), ⌊Real.logb 2 (k : ℝ)⌋) = 1538 + (n - 256 + 1) * 8 := by
    rw [h_sum_split, h_sum_part1, h_sum_part2]

  have h_eq_from_h0 : 1994 = 1538 + (n - 256 + 1) * 8 := by
    all_goals (zify; aesop)

  have h_n_eq_add : n = 312 := by
    classical
      ring_nf at h_eq_from_h0 ⊢
      repeat omega

  exact_mod_cast h_n_eq_add
