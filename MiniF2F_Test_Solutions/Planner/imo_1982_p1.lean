import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem imo_1982_p1
  (f : ℕ → ℕ)
  (h₀ : ∀ m n, (0 < m ∧ 0 < n) → f (m + n) = f m + f n ∨ f (m + n) = f m + f n + 1)
  (h₁ : f 2 = 0)
  (h₂ : 0 < f 3)
  (h₃ : f 9999 = 3333) :
  f 1982 = 660 := by

  have h_f1_eq_0 : f 1 = 0 := by
    have ht := h₀ 2 2 ⟨by simp, by simp⟩
    rcases h₀ 1 1 ⟨by omega, by omega⟩ with h|h <;>
        simp_all<;> linarith

  have h_f3_eq_1 : f 3 = 1 := by
    cases h₀ 1 2 ⟨by simp, by simp⟩ <;> simp_all

  have f_superadditive : ∀ m n, (0 < m ∧ 0 < n) → f (m + n) ≥ f m + f n := by
    intro m n h_nf
    cases' h₀ m n h_nf with h_add h_add <;> linarith

  have f_le_sum_plus_one : ∀ m n, (0 < m ∧ 0 < n) → f (m + n) ≤ f m + f n + 1 := by
    exact fun m n positive ↦
      (h₀ _ _ positive).elim (λ h ↦ by linarith) (λ h ↦ by linarith)

  have f_2n_ge_2fn : ∀ n, 0 < n → f (2 * n) ≥ 2 * f n := by
    intro n hfour
    obtain hc | hd := h₀ n n ⟨hfour, hfour⟩ <;>
      simp_all (config := {decide := true}) [two_mul] <;>
      linarith

  have f_3n_ge_3fn : ∀ n, 0 < n → f (3 * n) ≥ 3 * f n := by
    intro n hn_pos
    calc f (3 * n) = f (2 * n + n) := by ring_nf
      _     ≥ f (2 * n) + f n := f_superadditive _ _ ⟨by omega, hn_pos⟩
      _     ≥ 2 * f n + f n := by gcongr; exact f_2n_ge_2fn n hn_pos
      _     = 3 * f n := by ring

  have f_2n_le_2fn_plus_1 : ∀ n, 0 < n → f (2 * n) ≤ 2 * f n + 1 := by
    intro n h_pos
    calc f (2 * n)
      _ = f (n + n) := by rw [two_mul]
      _ ≤ f n + f n + 1 := by apply f_le_sum_plus_one; simp [h_pos]
        <;> linarith
    linarith

  have f_3n_le_3fn_plus_2 : ∀ n, 0 < n → f (3 * n) ≤ 3 * f n + 2 := by
    intro n hn_pos
    replace h₃ := h₃
    replace f_3n_ge_3fn := f_3n_ge_3fn n hn_pos
    specialize h₀ n (2*n) ⟨hn_pos, by omega⟩
    simp [(show 3 * n = n + 2 * n by ring)] at *
    cases' h₀ with h₅ h₅ <;>
    linarith [f_2n_le_2fn_plus_1 n hn_pos]

  have h_step1_distribute_sum : (∑ i in (Finset.Icc 1 3332 : Finset ℕ), ((↑(f (3 * (i + 1))) : ℤ) - ↑(f (3 * i)))) = (∑ i in (Finset.Icc 1 3332 : Finset ℕ), ↑(f (3 * (i + 1)))) - (∑ i in (Finset.Icc 1 3332 : Finset ℕ), ↑(f (3 * i))) := by
    rw[Finset.sum_sub_distrib] <;> norm_cast

  have h_step2_reindex_first_sum : (∑ i in (Finset.Icc 1 3332 : Finset ℕ), ↑(f (3 * (i + 1)))) = (∑ j in (Finset.Icc 2 3333 : Finset ℕ), ↑(f (3 * j))) := by
    have h_step2_change_index : (Finset.Icc 1 3332).image (fun i => i + 1) = Finset.Icc 2 3333
    ext x <;>simp (config := { contextual := true}) <;> omega
    clear h₀ h₁ h₂ h₃ f_superadditive f_le_sum_plus_one
              f_2n_ge_2fn f_3n_ge_3fn f_2n_le_2fn_plus_1 f_3n_le_3fn_plus_2 h_f1_eq_0 h_f3_eq_1
              h_step1_distribute_sum
    rw [← h_step2_change_index]
    rw[Finset.sum_image]
    exact fun a b c d => by simp_all

  have h_step3_split_off_last_term : (∑ j in (Finset.Icc 2 3333 : Finset ℕ), ↑(f (3 * j))) = ↑(f (3 * 3333)) + (∑ j in (Finset.Icc 2 3332 : Finset ℕ), ↑(f (3 * j))) := by
    rw [Finset.sum_Icc_succ_top] <;>
    try simp <;> try omega

  have h_step4_split_off_first_term : (∑ i in (Finset.Icc 1 3332 : Finset ℕ), ↑(f (3 * i))) = ↑(f (3 * 1)) + (∑ i in (Finset.Icc 2 3332 : Finset ℕ), ↑(f (3 * i))) := by
    symm <;> simp [Finset.Icc] <;> try rfl

  have h_step5_substitute_back : (∑ i in (Finset.Icc 1 3332 : Finset ℕ), ((↑(f (3 * (i + 1))) : ℤ) - ↑(f (3 * i)))) = (↑(f (3 * 3333)) + (∑ j in (Finset.Icc 2 3332 : Finset ℕ), ↑(f (3 * j)))) - (↑(f (3 * 1)) + (∑ i in (Finset.Icc 2 3332 : Finset ℕ), ↑(f (3 * i)))) := by
    zify [h_step1_distribute_sum,h_step2_reindex_first_sum,h_step3_split_off_last_term, h_step4_split_off_first_term] <;>
      linarith

  have h_sum_f_3_i_plus_1_minus_f_3_i : (∑ i in (Finset.Icc 1 3332 : Finset ℕ), ((↑(f (3 * (i + 1))) : ℤ) - ↑(f (3 * i)))) = ↑(f (3 * 3333)) - ↑(f (3 * 1)) := by
    simp [h_step5_substitute_back] at * <;>
    simp [*] <;> ring

  have h_sum_is_3332 : (∑ i in (Finset.Icc 1 3332 : Finset ℕ), ((↑(f (3 * (i + 1))) : ℤ) - ↑(f (3 * i)))) = 3332 := by
    repeat' rw [h_sum_f_3_i_plus_1_minus_f_3_i]; simp_all

  have h_diff_is_one_or_two : ∀ i, (1 ≤ i ∧ i ≤ 3332) → f (3 * (i + 1)) - f (3 * i) = 1 ∨ f (3 * (i + 1)) - f (3 * i) = 2 := by
    have help : ∀ (i : ℕ), 3 * i ≤ 9996 → 1 ≤ i ∧ i ≤ 3332 → f (3 * (i + 1)) - f (3 * i) = 1 ∨ f (3 * (i + 1)) - f (3 * i) = 2
    intro i hi_base hi
    replace h₀ := h₀ (3 * i) 3 ⟨by omega, by omega⟩
    simp_all [Nat.mul_add, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] <;>
      omega
    have := h_f3_eq_1
    have help' := this
    exact fun i hh => help i (by omega) hh

  have h_sum_ones_val : (∑ i in (Finset.Icc 1 3332 : Finset ℕ), 1) = 3332 := by
    simp [Finset.sum_const]

  have h_diff_of_sums_is_zero : (∑ i in (Finset.Icc 1 3332 : Finset ℕ), ((↑(f (3 * (i + 1))) : ℤ) - ↑(f (3 * i)))) - (∑ i in (Finset.Icc 1 3332 : Finset ℕ), (1 : ℤ)) = 0 := by
    rw [h_sum_is_3332] <;> norm_num [h_sum_ones_val]

  have h_sum_of_errors_is_zero1 : (∑ i in (Finset.Icc 1 3332 : Finset ℕ), ((↑(f (3 * (i + 1))) : ℤ) - (↑(f (3 * i)) : ℤ) - 1)) = (∑ i in (Finset.Icc 1 3332 : Finset ℕ), ((↑(f (3 * (i + 1))) : ℤ) - (↑(f (3 * i)) : ℤ))) - (∑ i in (Finset.Icc 1 3332 : Finset ℕ), (1 : ℤ)) := by
    rw [← Finset.sum_sub_distrib ]

  have h_sum_of_errors_is_zero2 : (∑ i in (Finset.Icc 1 3332 : Finset ℕ), ((↑(f (3 * (i + 1))) : ℤ) - ↑(f (3 * i)) - 1)) = 0 := by
    linarith

  have h_diff_ge_one : ∀ i, (1 ≤ i ∧ i ≤ 3332) → 1 ≤ f (3 * (i + 1)) - f (3 * i) := by
    case _ =>
      intro i h_i
      have h_err := h_diff_is_one_or_two i h_i
      rcases h_err with h_err | h_err <;> omega

  have h_error_term_is_nonneg : ∀ i, i ∈ Finset.Icc 1 3332 → 0 ≤ (↑(f (3 * (i + 1))) : ℤ) - ↑(f (3 * i)) - 1 := by
    intros i hi
    have := @h_diff_ge_one i <;> try simp at * <;> omega

  have h_error_is_zero : ∀ i, (1 ≤ i ∧ i ≤ 3332) → f (3 * (i + 1)) - f (3 * i) - 1 = 0 := by
    intro i h_i_in_range
    rcases h_diff_is_one_or_two i h_i_in_range with h_diff_is_one | h_diff_is_two
    rw [h_diff_is_one]
    norm_num [h_diff_is_two]
    have h_i_in_range_list := h_i_in_range
    rw [Finset.sum_eq_zero_iff_of_nonneg (h_error_term_is_nonneg )] at h_sum_of_errors_is_zero2
    have := h_sum_of_errors_is_zero2 i <| Finset.mem_Icc.mpr h_i_in_range_list <;>aesop
    specialize h_sum_of_errors_is_zero2 i left right
    first | omega | have h_val_of_f₃ : f (3*(i+1)) = 2 + f (3 * i) := by omega

  have h_f3k_recursion : ∀ k, (1 ≤ k ∧ k ≤ 3332) → f (3 * (k + 1)) = f (3 * k) + 1 := by
    exact fun k h_i => by have h_z := h_error_is_zero k h_i; have h_x := h_diff_ge_one k h_i; omega

  have h_f3k_eq_k : ∀ k, (1 ≤ k ∧ k ≤ 3333) → f (3 * k) = k := by
    intro k hk
    induction hk.left <;> simp_all [_root_.mul_add, h_f3k_recursion] <;> try omega

  have h_f_3k_plus_2 : ∀ k, 1 ≤ k → f (3 * k + 2) = f (3 * k) + f 2 ∨ f (3 * k + 2) = f (3 * k) + f 2 + 1 := by
    intro k h_k_ge_1
    refine (h₀ (3 * k) 2 ⟨?_, ?_⟩) <;> try  omega

  have h_f_3k_plus_2_domain : ∀ k, (1 ≤ k ∧ 3 * k + 2 < 9999) → f (3 * k + 2) = k ∨ f (3 * k + 2) = k + 1 := by
    intro k hk
    specialize h_f3k_eq_k k
    case _ =>
      have h : f (3 * k) = k := h_f3k_eq_k ⟨hk.1, by have := hk.2; omega⟩
      specialize h_f_3k_plus_2 k hk.1
      simp [h_f3k_eq_k, h₁] at h_f_3k_plus_2
      omega

  have h_f_3k_plus_2_bound : ∀ k, (1 ≤ k ∧ 3 * (3 * k + 2) ≤ 9999) → 3 * f (3 * k + 2) ≤ f (3 * (3 * k + 2)) := by
    intro k hk_3333
    apply f_3n_ge_3fn <;>        omega

  have h_f_3k_plus_2_bound_subst : ∀ k, (1 ≤ k ∧ 3 * (3 * k + 2) ≤ 9999) → 3 * f (3 * k + 2) ≤ 3 * k + 2 := by
    intro k h_valid
    specialize h_f_3k_plus_2_bound k h_valid
    linarith [h_f_3k_plus_2_bound, h_f3k_eq_k (3*k+2) ⟨by omega, by omega⟩]

  have h_f_3k_plus_2_cannot_be_k_plus_1 : ∀ k, (1 ≤ k ∧ 3 * (3 * k + 2) ≤ 9999) → f (3 * k + 2) ≠ k + 1 := by
    intros k h_step5_1_3
    by_contra h_contra
    have := h_f_3k_plus_2_bound_subst k <;> have h_too_big := h_contra <;> omega

  have h_f_3k_plus_2_eq_k : ∀ k, (1 ≤ k ∧ 3 * (3 * k + 2) ≤ 9999) → f (3 * k + 2) = k := by
    focus any_goals intro k h_hk_; specialize h_f_3k_plus_2_domain k; specialize h_f_3k_plus_2_bound_subst k <;> omega

  have h_f1982_from_formula : f (3 * 660 + 2) = 660 := by
    exact  h_f_3k_plus_2_eq_k  (660 : ℕ)  ⟨by  omega       , by omega⟩           <;> norm_num     <;> omega         <;> norm_num     <;> omega

  norm_num  at h_f1982_from_formula  <;>  simp  [h_f1982_from_formula]
