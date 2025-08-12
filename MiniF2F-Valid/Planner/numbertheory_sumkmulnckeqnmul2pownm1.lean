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


theorem numbertheory_sumkmulnckeqnmul2pownm1 (n : ℕ) (h₀ : 0 < n) :
  (∑ k in Finset.Icc 1 n, k * Nat.choose n k) = n * 2 ^ (n - 1) := by'

  suffices h_one_le_n : 1 ≤ n
  suffices h_k_bounds : ∀ k ∈ (Finset.Icc 1 n : Finset ℕ), 1 ≤ k ∧ k ≤ n
  suffices h_k_pos : ∀ k ∈ (Finset.Icc 1 n : Finset ℕ), 0 < k
  suffices h_k_le_n : ∀ k ∈ (Finset.Icc 1 n : Finset ℕ), k ≤ n
  suffices h_n_minus_one_def : 0 < n → n - 1 + 1 = n
  suffices h_k_minus_one_le_n_minus_one : ∀ k ∈ (Finset.Icc 1 n : Finset ℕ), k - 1 ≤ n - 1
  suffices h_choose_identity_prereq : ∀ k ∈ (Finset.Icc 1 n : Finset ℕ), 0 < k ∧ k ≤ n
  suffices h_mul_choose_eq : ∀ k ∈ (Finset.Icc 1 n : Finset ℕ), (k : ℕ) * n.choose k = n * (n - 1).choose (k - 1)
  suffices h_sum_rewritten : ∑ k in (Finset.Icc 1 n : Finset ℕ), k * n.choose k = ∑ k in (Finset.Icc 1 n : Finset ℕ), n * (n - 1).choose (k - 1)
  suffices h_sum_mul_distrib : ∑ k in (Finset.Icc 1 n : Finset ℕ), n * (n - 1).choose (k - 1) = n * ∑ k in (Finset.Icc 1 n : Finset ℕ), (n - 1).choose (k - 1)
  suffices h_main_sum_eq_mul_of_inner_sum : ∑ k in (Finset.Icc 1 n : Finset ℕ), k * n.choose k = n * ∑ k in (Finset.Icc 1 n : Finset ℕ), (n - 1).choose (k - 1)
  suffices h_inner_sum_reindexed : ∑ k in (Finset.Icc 1 n : Finset ℕ), (n - 1).choose (k - 1) = ∑ j in (Finset.Icc 0 (n - 1) : Finset ℕ), (n - 1).choose j
  suffices h_n_minus_one_add_one_eq_n : (n - 1) + 1 = n
  suffices h_Icc_zero_eq_range_step1 : (Finset.Icc 0 (n - 1) : Finset ℕ) = Finset.range ((n - 1) + 1)
  suffices h_Icc_zero_eq_range_step2 : (Finset.Icc 0 (n - 1) : Finset ℕ) = Finset.range n
  suffices h_reindexed_sum_eq_range_sum : ∑ j in (Finset.Icc 0 (n - 1) : Finset ℕ), (n - 1).choose j = ∑ j in (Finset.range n : Finset ℕ), (n - 1).choose j
  suffices h_sum_choose_lemma_form : ∑ k in Finset.range ((n - 1) + 1), (n - 1).choose k = 2 ^ (n - 1)
  suffices h_range_sum_eq_pow_two : ∑ j in (Finset.range n : Finset ℕ), (n - 1).choose j = 2 ^ (n - 1)
  suffices h_reindexed_sum_eq_pow_two : ∑ j in (Finset.Icc 0 (n - 1) : Finset ℕ), (n - 1).choose j = 2 ^ (n - 1)
  suffices h_inner_sum_final_value : ∑ k in (Finset.Icc 1 n : Finset ℕ), (n - 1).choose (k - 1) = 2 ^ (n - 1)
  suffices h_mul_of_inner_sum_with_value : n * (∑ k in (Finset.Icc 1 n : Finset ℕ), (n - 1).choose (k - 1)) = n * 2 ^ (n - 1)

  linarith [h_main_sum_eq_mul_of_inner_sum , h_inner_sum_final_value ,  h_mul_of_inner_sum_with_value]
  rw [h_inner_sum_final_value]
  repeat erw [h_inner_sum_reindexed]
  exact h_reindexed_sum_eq_pow_two
  aesop
  rw [h_n_minus_one_add_one_eq_n] at h_sum_choose_lemma_form
  exact h_sum_choose_lemma_form
  simp [Nat.sum_range_choose]
  rw [h_Icc_zero_eq_range_step2]
  rw [h_Icc_zero_eq_range_step1]
  congr
  rw [Finset.range_eq_Ico, @Nat.Ico_succ_right]
  exact h_n_minus_one_def h₀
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
  rw [h_sum_rewritten,
      h_sum_mul_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  all_goals simpa [mul_comm,mul_assoc,mul_left_comm] using h_mul_choose_eq
  simp [choose, h_k_pos, h_k_le_n]
  intro k hk1 hk2n
  obtain ⟨_, hkn⟩ :=  h_k_bounds k (by aesop )
  cases' n with n <;> cases' k with k
    <;> aesop
  rw [ choose_succ_succ , succ_mul_choose_eq]
  have hsucc  : k + 1 = k.succ
  rfl
  simp [mul_add, choose_succ_succ, mul_comm, mul_left_comm]
  case _ => exact λ k => by simp_all
  intro k hk_in_bounds
  case _ =>
    have hk_le_n : k ≤ n := h_k_le_n k hk_in_bounds
    exact Nat.pred_le_pred hk_le_n
  induction n <;> simp [Nat.sub_add_cancel, *]
  simp [*] at * <;> try tauto
  classical
    intros k hk_center
  have hk_bounds := h_k_bounds k hk_center
  linarith
  simp [ Finset.mem_Icc , h₀, h_one_le_n]
  linarith [h₀]
