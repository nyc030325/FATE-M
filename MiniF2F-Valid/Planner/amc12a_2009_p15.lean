import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem amc12a_2009_p15 (n : ℕ) (h₀ : 0 < n)
  (h₁ : (∑ k in Finset.Icc 1 n, ↑k * Complex.I ^ k) = 48 + 49 * Complex.I) : n = 97 := by

  have h_sum_block_val (j : ℕ) : ∑ k in (Finset.Icc (4 * j + 1) (4 * j + 4) : Finset ℕ), (k : ℂ) * Complex.I ^ k = 2 - 2 * Complex.I := by
    induction j <;> simp_all [Finset.sum_Icc_succ_top, pow_succ]
    apply eq_of_sub_eq_zero<;>
      ring_nf
        <;> simp [Complex.ext_iff]
    simp_all [pow_add, pow_mul, pow_one, mul_add]
    repeat' rw [Complex.ext_iff] at *; ring_nf at * <;> simp_all <;> linarith

  have h_sum_of_4_blocks (m : ℕ) : ∑ k in (Finset.Icc 1 (4 * m) : Finset ℕ), (k : ℂ) * Complex.I ^ k = ↑m * (2 - 2 * Complex.I) := by
    induction' m with d hd  <;> simp_all [Finset.sum_Icc_succ_top, ← add_mul]
    simp_all [Nat.mul_add, Finset.sum_Icc_succ_top, Complex.ext_iff]
    exact ⟨by linarith [h_sum_block_val d], by linarith [h_sum_block_val d]⟩

  have h_sum_of_4_blocks_expanded (m : ℕ) : ∑ k in (Finset.Icc 1 (4 * m) : Finset ℕ), (k : ℂ) * Complex.I ^ k = 2 * ↑m - 2 * ↑m * Complex.I := by
    convert h_sum_of_4_blocks m using 1 <;> ring

  have h_sum_split_by_rem : (∑ k in (Finset.Icc 1 n : Finset ℕ), (k : ℂ) * Complex.I ^ k) = (∑ k in (Finset.Icc 1 (4 * (n / 4)) : Finset ℕ), (k : ℂ) * Complex.I ^ k) + ∑ k in (Finset.Icc (4 * (n / 4) + 1) n : Finset ℕ), (k : ℂ) * Complex.I ^ k := by
    rw [add_comm]
    simp only [h_sum_of_4_blocks, add_right_inj]
    clear h₁
      <;> have h₁ := h_sum_of_4_blocks (n / 4)
    nth_rewrite 1 [← h₁]
    rw [←Finset.sum_union]
    have : 4 * (n / 4) ≤ n
    apply Nat.mul_div_le
    clear h₁ h_sum_of_4_blocks h_sum_of_4_blocks_expanded h_sum_block_val
    rw [Finset.sum_union] <;> try aesop
    have  : n / 4 * 4 = 4 * (n / 4) := by ring
    set k : ℕ := n / 4
    set m := 4 * k
    have key : Finset.Icc (1 : ℕ) n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n
    ext x  <;> simp
    omega <;> aesop?
    nth_rewrite 1 [key]
    rw [Finset.sum_union] <;> try apply Finset.disjoint_left.2 <;> simp [m]
    ac_rfl
    classical   omega
    simp [ Finset.disjoint_iff_ne ] <;> omega
    repeat rw [Finset.disjoint_iff_ne]
    intro a ha  b
    aesop (add norm simp [h₀])
    let m := n / 4
    have h_im := h_sum_of_4_blocks_expanded (m + 1)
    simp [add_mul, Finset.sum_Icc_succ_top] at h_im
    simp [Finset.sum_Icc_succ_top,mul_add] at h_im
    norm_num [Complex.ext_iff, pow_add, mul_add, add_mul] at h_im
    norm_num [pow_three, pow_mul] at h_im <;>
    revert h_im
    simp [add_assoc, add_left_comm, add_comm]
    simp_all [Complex.ext_iff]
    classical
      ring
      omega

  have h_sum_base : ∑ k in (Finset.Icc 1 (4 * (n / 4)) : Finset ℕ), (k : ℂ) * Complex.I ^ k = 2 * ↑(n / 4) - 2 * ↑(n / 4) * Complex.I := by
    convert h_sum_of_4_blocks_expanded  (n / 4)

  have h_sum_if_n_mod_4_eq_0 : n % 4 = 0 → (∑ k in (Finset.Icc 1 n : Finset ℕ), (k : ℂ) * Complex.I ^ k) = 2 * ↑(n / 4) - 2 * ↑(n / 4) * Complex.I := by
    intro h_mod_4
    convert h_sum_split_by_rem using 1 <;> simp [h_sum_base, h_mod_4]
    have h_n: 4 * (n / 4) = n := by omega
    simp [h_mod_4, h_n, Complex.ext_iff] at h₁ h_sum_split_by_rem ⊢

  have h_sum_if_n_mod_4_eq_1 : n % 4 = 1 → (∑ k in (Finset.Icc 1 n : Finset ℕ), (k : ℂ) * Complex.I ^ k) = 2 * ↑(n / 4) + (2 * ↑(n / 4) + 1) * Complex.I := by
    intros h_mod_4_eq_1
    rw [show n = 4*(n/4) +1 by omega, Finset.sum_Icc_succ_top]
    try simp_all [pow_add, pow_mul, Complex.ext_iff]
    rewrite [show (4 * (n / 4) + 1) / 4 = n / 4  by omega]
    exact ⟨rfl, by ring⟩
    apply Nat.le_add_left 1 (4 * (n / 4))

  have h_sum_if_n_mod_4_eq_2 : n % 4 = 2 → (∑ k in (Finset.Icc 1 n : Finset ℕ), (k : ℂ) * Complex.I ^ k) = -2 * ↑(n / 4) - 2 + (2 * ↑(n / 4) + 1) * Complex.I := by
    by_cases h: n % 4 = 2<;> simp_all
    revert h₁ h_sum_split_by_rem
    have hn  : n = 4 * (n / 4) + 2
    on_goal 1 =>
      have h' := Nat.div_add_mod n 4
      simp [h] at h'
      linarith
    set m : ℕ := n / 4
    simp [hn, Finset.sum_Icc_succ_top, h_sum_of_4_blocks, Complex.ext_iff]
    cases m<;> simp [pow_add, pow_mul, Complex.ext_iff] <;> norm_num
    ring
    <;> simp_all

  have h_sum_if_n_mod_4_eq_3 : n % 4 = 3 → (∑ k in (Finset.Icc 1 n : Finset ℕ), (k : ℂ) * Complex.I ^ k) = -2 * ↑(n / 4) - 2 - (2 * ↑(n / 4) + 2) * Complex.I := by
    by_cases rem_3 : n % 4 = 3 <;> simp_all
    revert h₁ h_sum_split_by_rem
    set m : ℕ := n / 4
    have  : n = 4 * m + 3 := by omega
    simp_all [Finset.sum_Icc_succ_top, add_assoc]
    rw [ Complex.ext_iff ] <;> try simp [pow_add, pow_mul, pow_one, mul_add]; ring
    simp [pow_three, Complex.ext_iff] <;> ring_nf <;> intro h_re h_im <;> simp_all

  have h_case_0_re_im : n % 4 = 0 → 2 * (n / 4) = 48 ∧ -(2 * (↑(n / 4) : ℤ)) = 49 := by
    first |nlinarith|simp [h_sum_if_n_mod_4_eq_0] at *
    by_cases hr : n % 4 = 0 <;> simp_all [Complex.ext_iff]
    first | nlinarith |norm_cast at *

  have h_n_mod_4_ne_0 : n % 4 ≠ 0 := by
    refine' fun H => _
    have H' := h_case_0_re_im H <;>
      norm_cast at H' <;>
      omega

  have h_case_2_re_im : n % 4 = 2 → -(2 * (↑(n / 4) : ℤ)) - 2 = 48 ∧ 2 * (n / 4) + 1 = 49 := by
    all_goals norm_cast at * <;> simp_all [Complex.ext_iff]
    intro h_mod_4_eq_2
    replace h_im := h_sum_if_n_mod_4_eq_2 h_mod_4_eq_2
    refine' ⟨_, Eq.symm _⟩ <;> try { linarith }

  have h_case_2_m_val : n % 4 = 2 → n / 4 = 24 := by
    cases h_rem  : n % 4 <;> simp_all <;> try omega

  have h_n_mod_4_ne_2 : n % 4 ≠ 2 := by
    first| omega | intro h; specialize h_sum_if_n_mod_4_eq_2 h; rw [h_sum_if_n_mod_4_eq_2] at h₁

  have h_case_3_re_im : n % 4 = 3 → -(2 * (↑(n / 4) : ℤ)) - 2 = 48 ∧ -(2 * (↑(n / 4) : ℤ)) - 2 = 49 := by
    revert h_sum_if_n_mod_4_eq_3 h_sum_if_n_mod_4_eq_2 h_sum_if_n_mod_4_eq_1
    by_cases n % 4 = 1 <;> by_cases n % 4 = 3 <;> simp_all
    contrapose! <;> simp [Complex.ext_iff] at * <;> norm_cast at * <;> omega

  have h_n_mod_4_ne_3 : n % 4 ≠ 3 := by
    by_contra h_n_mod_4_eq_3
    specialize h_case_3_re_im h_n_mod_4_eq_3 <;> norm_cast at * <;> linarith

  have h_n_mod_4_is_1 : n % 4 = 1 := by
    unhygienic
      have h := Nat.mod_lt n (by omega : 0 < 4)
      omega

  have h_final_eq_from_h1 : 2 * ↑(n / 4) + (2 * ↑(n / 4) + 1) * Complex.I = 48 + 49 * Complex.I := by
    simp_all [Complex.ext_iff, h_n_mod_4_is_1] <;> norm_cast

  have h_final_re_eq : 2 * (n / 4) = 48 := by
    simp [Complex.ext_iff] at * <;> norm_cast at * <;> omega

  have h_n_div_4_is_24 : n / 4 = 24 := by
    linarith [(by aesop : 0 ≤ n/4)]

  have h_n_val_subst : n = 4 * 24 + 1 := by
    unhygienic with_reducible omega

  exact_mod_cast h_n_val_subst
