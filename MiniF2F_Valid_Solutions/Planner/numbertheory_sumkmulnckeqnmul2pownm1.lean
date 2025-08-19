import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem numbertheory_sumkmulnckeqnmul2pownm1 (n : ℕ) (h₀ : 0 < n) :
  (∑ k in Finset.Icc 1 n, k * Nat.choose n k) = n * 2 ^ (n - 1) := by

  have h_one_le_n : 1 ≤ n := by
    linarith [h₀]

  have h_k_bounds : ∀ k ∈ (Finset.Icc 1 n : Finset ℕ), 1 ≤ k ∧ k ≤ n := by
    simp [ Finset.mem_Icc , h₀, h_one_le_n]

  have h_k_pos : ∀ k ∈ (Finset.Icc 1 n : Finset ℕ), 0 < k := by
    classical
      intros k hk_center
    have hk_bounds := h_k_bounds k hk_center
    linarith

  have h_k_le_n : ∀ k ∈ (Finset.Icc 1 n : Finset ℕ), k ≤ n := by
    simp [*] at * <;> try tauto

  have h_n_minus_one_def : 0 < n → n - 1 + 1 = n := by
    induction n <;> simp [Nat.sub_add_cancel, *]

  have h_k_minus_one_le_n_minus_one : ∀ k ∈ (Finset.Icc 1 n : Finset ℕ), k - 1 ≤ n - 1 := by
    intro k hk_in_bounds
    case _ =>
      have hk_le_n : k ≤ n := h_k_le_n k hk_in_bounds
      exact Nat.pred_le_pred hk_le_n

  have h_choose_identity_prereq : ∀ k ∈ (Finset.Icc 1 n : Finset ℕ), 0 < k ∧ k ≤ n := by
    case _ => exact λ k => by simp_all

  have h_mul_choose_eq : ∀ k ∈ (Finset.Icc 1 n : Finset ℕ), (k : ℕ) * n.choose k = n * (n - 1).choose (k - 1) := by
    simp [choose, h_k_pos, h_k_le_n]
    intro k hk1 hk2n
    obtain ⟨_, hkn⟩ :=  h_k_bounds k (by aesop )
    cases' n with n <;> cases' k with k
      <;> aesop
    rw [ choose_succ_succ , succ_mul_choose_eq]
    have hsucc  : k + 1 = k.succ
    rfl
    simp [mul_add, choose_succ_succ, mul_comm, mul_left_comm]

  have h_sum_rewritten : ∑ k in (Finset.Icc 1 n : Finset ℕ), k * n.choose k = ∑ k in (Finset.Icc 1 n : Finset ℕ), n * (n - 1).choose (k - 1) := by
    apply Finset.sum_congr rfl
    all_goals simpa [mul_comm,mul_assoc,mul_left_comm] using h_mul_choose_eq

  have h_sum_mul_distrib : ∑ k in (Finset.Icc 1 n : Finset ℕ), n * (n - 1).choose (k - 1) = n * ∑ k in (Finset.Icc 1 n : Finset ℕ), (n - 1).choose (k - 1) := by
    rw [Finset.mul_sum]

  have h_main_sum_eq_mul_of_inner_sum : ∑ k in (Finset.Icc 1 n : Finset ℕ), k * n.choose k = n * ∑ k in (Finset.Icc 1 n : Finset ℕ), (n - 1).choose (k - 1) := by
    rw [h_sum_rewritten,
        h_sum_mul_distrib]

  have h_inner_sum_reindexed : ∑ k in (Finset.Icc 1 n : Finset ℕ), (n - 1).choose (k - 1) = ∑ j in (Finset.Icc 0 (n - 1) : Finset ℕ), (n - 1).choose j := by
    nth_rw 2 [← Finset.card_range (n - 1)]
    generalize hl : (n - 1) = l
    cases' n with n <;> simp_all
    clear h_main_sum_eq_mul_of_inner_sum h_sum_rewritten h_mul_choose_eq h_choose_identity_prereq h_n_minus_one_def
    have aux₁  : Finset.Icc 0 n = Finset.image (fun x ↦ x - 1) (Finset.Icc 1 (n + 1))
    obtain rfl | hn := Decidable.eq_or_ne n 0
    simp
    ext a
    simp only [Finset.mem_Icc, Finset.mem_image, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    apply Iff.intro
    rintro ⟨_, h⟩
    use a + 1 <;>
    omega
    rintro ⟨b, ⟨_, h'⟩,  rfl⟩
    omega
    nth_rw 1 [aux₁]
    clear aux₁
    rw [← Finset.sum_image]
    simp
    omega

  have h_n_minus_one_add_one_eq_n : (n - 1) + 1 = n := by
    exact h_n_minus_one_def h₀

  have h_Icc_zero_eq_range_step1 : (Finset.Icc 0 (n - 1) : Finset ℕ) = Finset.range ((n - 1) + 1) := by
    rw [Finset.range_eq_Ico, @Nat.Ico_succ_right]

  have h_Icc_zero_eq_range_step2 : (Finset.Icc 0 (n - 1) : Finset ℕ) = Finset.range n := by
    rw [h_Icc_zero_eq_range_step1]
    congr

  have h_reindexed_sum_eq_range_sum : ∑ j in (Finset.Icc 0 (n - 1) : Finset ℕ), (n - 1).choose j = ∑ j in (Finset.range n : Finset ℕ), (n - 1).choose j := by
    rw [h_Icc_zero_eq_range_step2]

  have h_sum_choose_lemma_form : ∑ k in Finset.range ((n - 1) + 1), (n - 1).choose k = 2 ^ (n - 1) := by
    simp [Nat.sum_range_choose]

  have h_range_sum_eq_pow_two : ∑ j in (Finset.range n : Finset ℕ), (n - 1).choose j = 2 ^ (n - 1) := by
    rw [h_n_minus_one_add_one_eq_n] at h_sum_choose_lemma_form
    exact h_sum_choose_lemma_form

  have h_reindexed_sum_eq_pow_two : ∑ j in (Finset.Icc 0 (n - 1) : Finset ℕ), (n - 1).choose j = 2 ^ (n - 1) := by
    aesop

  have h_inner_sum_final_value : ∑ k in (Finset.Icc 1 n : Finset ℕ), (n - 1).choose (k - 1) = 2 ^ (n - 1) := by
    repeat erw [h_inner_sum_reindexed]
    exact h_reindexed_sum_eq_pow_two

  have h_mul_of_inner_sum_with_value : n * (∑ k in (Finset.Icc 1 n : Finset ℕ), (n - 1).choose (k - 1)) = n * 2 ^ (n - 1) := by
    rw [h_inner_sum_final_value]

  linarith [h_main_sum_eq_mul_of_inner_sum , h_inner_sum_final_value ,  h_mul_of_inner_sum_with_value]
