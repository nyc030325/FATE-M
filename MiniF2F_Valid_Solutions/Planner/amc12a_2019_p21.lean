import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem amc12a_2019_p21 (z : ℂ) (h₀ : z = (1 + Complex.I) / Real.sqrt 2) :
  ((∑ k : ℤ in Finset.Icc 1 12, z ^ k ^ 2) * (∑ k : ℤ in Finset.Icc 1 12, 1 / z ^ k ^ 2)) = 36 := by

  have h_z_polar : z = Complex.exp (Complex.I * (Real.pi / 4)) := by
    cases h₀  <;> simp [Complex.ext_iff]
    constructor <;> field_simp [Complex.exp_re,Complex.exp_im] <;> ring <;> symm

  have h_z_pow_8 : z ^ 8 = 1 := by
    simp [h_z_polar, mul_assoc, ← Complex.exp_nat_mul]
    field_simp [Complex.ext_iff, mul_left_comm]
    norm_num [mul_div_assoc] <;> simp [← mul_assoc]
    ring_nf     <;> simp [Complex.exp_re, Complex.exp_im] <;> norm_num
    simpa [show Real.pi * 2 = 2 * Real.pi by ring]
      using ⟨cos_two_mul Real.pi, sin_two_mul Real.pi⟩

  have h_z_pow_4 : z ^ 4 = -1 := by
    have II : 8 = 2 * 4 := by norm_num;
    field_simp [h₀] at h_z_pow_8 ⊢
    field_simp [pow_succ] at h_z_pow_8 ⊢
    norm_num [Complex.ext_iff, ← sq] at *
    norm_num at * <;> ring_nf at * <;> simp_all [Complex.ext_iff ]
    all_goals norm_cast at * <;>
      aesop

  have h_inv_z : 1 / z = z ^ 7 := by
    by_cases h : z = 0
    simp [pow_succ, h] at h_z_pow_4
    field_simp [← pow_succ, h_z_pow_8, h_z_pow_4, h]

  have h_inv_z_pow_k_sq : ∀ k : ℤ, 1 / (z ^ (k ^ 2)) = z ^ (-(k ^ 2)) := by
    simp_all [Complex.ext_iff, even_iff_two_dvd]

  have h_z_pow_period : ∀ (n : ℤ), z ^ n = z ^ (n % 8) := by
    intro n_1
    have hm  : n_1 = n_1 % 8 + (n_1 / 8) * 8
    classical
      have h₁ := n_1 / 8
      omega
    nth_rewrite 1 [hm]
    have hmt: n_1 % 8 < 8 := Int.emod_lt _ (by omega)
    have hmb: n_1 % 8 ≥ -8 := by omega
    have hrw  : z ^ ((n_1 % 8) + (n_1 / 8) * 8) = z ^ (n_1 % 8) * (z ^ 8) ^ (n_1 / 8)
    nth_rw 3 [← pow_one z]
    group
    rw [zpow_add₀]
    simp [h_z_polar]
    rw [hrw,h_z_pow_8]
    simp

  have h_odd_k_sq_mod_8 : ∀ (k : ℤ), k % 2 ≠ 0 → k ^ 2 % 8 = 1 := by
    intro k h_k_mod_2
    revert h_k_mod_2
    cases' k.even_or_odd' with heven hodd
    rcases hodd with rfl|rfl <;>
      simp [pow_succ, Int.mul_emod, Int.add_emod, Int.mod_self]
    have := Int.emod_nonneg heven (by norm_num : (8 : ℤ) ≠ 0)
    have : heven % 8 < 8 := Int.emod_lt_of_pos heven (by decide)
    interval_cases heven % 8<;> trivial

  have h_2_mod_4_k_sq_mod_8 : ∀ (k : ℤ), k % 4 = 2 → k ^ 2 % 8 = 4 := by
    intro k h_2
    obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := Int.even_or_odd k
    obtain ⟨n, rfl⟩ | ⟨n, rfl⟩ := Int.even_or_odd w <;> ring_nf at * <;> omega
    simp [ sq, Int.add_emod, Int.mul_emod, h_2]
    revert h_2  <;>  omega

  have h_0_mod_4_k_sq_mod_8 : ∀ (k : ℤ), k % 4 = 0 → k ^ 2 % 8 = 0 := by
    intros k h_4_dvd_k
    obtain ⟨n, rfl⟩:=Int.dvd_of_emod_eq_zero h_4_dvd_k
    simp [mul_pow, Int.mul_emod, h_4_dvd_k]

  have h_z_pow_k2_odd : ∀ k ∈ (Finset.Icc 1 12 : Finset ℤ), k % 2 ≠ 0 → z ^ (k ^ 2) = z := by
    simp_all

  have h_z_pow_k2_2m4 : ∀ k ∈ (Finset.Icc 1 12 : Finset ℤ), k % 4 = 2 → z ^ (k ^ 2) = -1 := by
    set_option tactic.skipAssignedInstances false in
      intro k h_k _; have h := h_2_mod_4_k_sq_mod_8 k (by omega); simp [h_z_pow_period, h]
    simp [h_z_pow_4]
    try simpa

  have h_z_pow_k2_0m4 : ∀ k ∈ (Finset.Icc 1 12 : Finset ℤ), k % 4 = 0 → z ^ (k ^ 2) = 1 := by
    intro k hind h
    have h_sq_mod := h_0_mod_4_k_sq_mod_8 k h
    rw [h_z_pow_period, h_sq_mod, zpow_zero]

  have h_odd_finset : (Finset.Icc 1 12 : Finset ℤ).filter (fun k => k % 2 ≠ 0) = ({1, 3, 5, 7, 9, 11} : Finset ℤ) := by
    classical aesop

  have h_2m4_finset : (Finset.Icc 1 12 : Finset ℤ).filter (fun k => k % 4 = 2) = ({2, 6, 10} : Finset ℤ) := by
    ext m <;>
      simp <;> omega

  have h_0m4_finset : (Finset.Icc 1 12 : Finset ℤ).filter (fun k => k % 4 = 0) = ({4, 8, 12} : Finset ℤ) := by
    decide

  have h_sum1_decomposed : (∑ k in (Finset.Icc 1 12 : Finset ℤ), z ^ k ^ 2) = (∑ k in ({1, 3, 5, 7, 9, 11} : Finset ℤ), z ^ k ^ 2) + (∑ k in ({2, 6, 10} : Finset ℤ), z ^ k ^ 2) + (∑ k in ({4, 8, 12} : Finset ℤ), z ^ k ^ 2) := by
    have h_123456789101112m8 : Finset.Icc (1 : ℤ) 12 = {1, 2, 3, 4 ,5, 6, 7, 8, 9, 10, 11, 12} := by rfl
    rw [h_123456789101112m8] at *
    simp [add_assoc, add_left_comm, add_comm]

  have h_sum_odd_part : (∑ k in ({1, 3, 5, 7, 9, 11} : Finset ℤ), z ^ k ^ 2) = (6 : ℂ) * z := by
    simp [h_z_pow_k2_odd 1 (by decide) (by decide), h_z_pow_k2_odd 3 (by decide) (by decide),
      h_z_pow_k2_odd 5 (by decide) (by decide), h_z_pow_k2_odd 7 (by decide) (by decide),
      h_z_pow_k2_odd 9 (by decide) (by decide), h_z_pow_k2_odd 11 (by decide) (by decide) ]
    repeat' rw [h_z_pow_period]; norm_num
    ring  <;> simp  <;> done

  have h_sum_2m4_part : (∑ k in ({2, 6, 10} : Finset ℤ), z ^ k ^ 2) = -3 := by
    rw [Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton]
    have hj := h_z_pow_period 2
    have hk := h_z_pow_period 6
    norm_num [h_z_pow_8,h_z_pow_4,h_z_pow_period,h_2m4_finset] at *
    norm_num [h₀, h_z_polar, Complex.ext_iff] at * <;> ring
    norm_num [pow_succ, mul_add, add_mul,Complex.mul_re,Complex.mul_im]
    field_simp [pow_succ, Complex.ext_iff] <;> norm_cast <;> ring
    norm_num [Complex.ext_iff, pow_succ] <;> norm_num
    simp [ pow_three] <;> norm_num <;> ring
    norm_num [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring]
    simp            <;> norm_num
    decide

  have h_sum_0m4_part : (∑ k in ({4, 8, 12} : Finset ℤ), z ^ k ^ 2) = 3 := by
    try simp_all (config := {decide:= true})
      <;> ring

  have h_sum1_val : (∑ k in (Finset.Icc 1 12 : Finset ℤ), z ^ k ^ 2) = (6 : ℂ) * z - 3 + 3 := by
    simp [h_sum1_decomposed,h_sum_odd_part,h_sum_2m4_part,h_sum_0m4_part]

  have h_sum1_final : (∑ k in (Finset.Icc 1 12 : Finset ℤ), z ^ k ^ 2) = (6 : ℂ) * z := by
    field_simp[h_sum1_val]

  have h_z_inv_pow_k2_odd : ∀ k ∈ (Finset.Icc 1 12 : Finset ℤ), k % 2 ≠ 0 → 1 / z ^ (k ^ 2) = z ^ 7 := by
    clear  h_inv_z_pow_k_sq h_z_pow_k2_odd h_z_pow_k2_2m4 h_z_pow_k2_0m4 h_odd_finset h_2m4_finset  h_0m4_finset  h_sum1_decomposed h_sum_odd_part h_sum_2m4_part  h_sum_0m4_part  h_sum1_val h_sum1_final
    intro k hk hhk
    simp_all[Finset.mem_Icc]

  have h_z_inv_pow_k2_2m4 : ∀ k ∈ (Finset.Icc 1 12 : Finset ℤ), k % 4 = 2 → 1 / z ^ (k ^ 2) = -1 := by
    intro k h_k_range h_k_mod_4
    specialize h_inv_z_pow_k_sq k
    simp [h_inv_z_pow_k_sq, h_z_pow_k2_2m4 k h_k_range h_k_mod_4]

  have h_z_inv_pow_k2_0m4 : ∀ k ∈ (Finset.Icc 1 12 : Finset ℤ), k % 4 = 0 → 1 / z ^ (k ^ 2) = 1 := by
    intro k  hk h
    have := h_z_pow_k2_0m4 k hk h
    rw [this, div_one]

  have h_sum2_decomposed : (∑ k in (Finset.Icc 1 12 : Finset ℤ), 1 / z ^ k ^ 2) = (∑ k in ({1, 3, 5, 7, 9, 11} : Finset ℤ), 1 / z ^ k ^ 2) + (∑ k in ({2, 6, 10} : Finset ℤ), 1 / z ^ k ^ 2) + (∑ k in ({4, 8, 12} : Finset ℤ), 1 / z ^ k ^ 2) := by
    rw[Finset.Icc]
    clear h_z_inv_pow_k2_odd h_z_inv_pow_k2_2m4 h_z_inv_pow_k2_0m4
    clear h_sum1_val h_sum1_decomposed h_sum1_final  h_sum_odd_part h_sum_2m4_part h_sum_0m4_part
    clear h_odd_k_sq_mod_8 h_2_mod_4_k_sq_mod_8 h_0_mod_4_k_sq_mod_8
    clear h_z_pow_k2_odd h_z_pow_k2_2m4 h_z_pow_k2_0m4
    simp [LocallyFiniteOrder.finsetIcc, Finset.Icc, h_inv_z_pow_k_sq ]
    simp_rw [Finset.sum_range_succ] <;> norm_cast <;> simp [Finset.sum_singleton] <;> try rfl
    ring    <;> norm_num

  have h_sum_inv_odd_part : (∑ k in ({1, 3, 5, 7, 9, 11} : Finset ℤ), 1 / z ^ k ^ 2) = (6 : ℂ) * z ^ 7 := by
    simp [Finset.sum_insert,
      Finset.Icc, h_z_inv_pow_k2_odd, h_z_inv_pow_k2_2m4, h_z_inv_pow_k2_0m4, h_2_mod_4_k_sq_mod_8, h_0_mod_4_k_sq_mod_8, h_odd_k_sq_mod_8]
    simp [← h_inv_z, ← h_inv_z_pow_k_sq, h_z_pow_period]
    group <;> simp_all [h_inv_z, h_z_inv_pow_k2_odd, h_z_inv_pow_k2_2m4, h_z_inv_pow_k2_0m4, h_z_inv_pow_k2_0m4 ]

  have h_sum_inv_2m4_part : (∑ k in ({2, 6, 10} : Finset ℤ), 1 / z ^ k ^ 2) = -3 := by
    rw [
      Finset.sum_insert,
      Finset.sum_insert,
      Finset.sum_singleton,
      h_z_inv_pow_k2_2m4 2 (by decide) (by decide),
      h_z_inv_pow_k2_2m4 6 (by decide) (by decide),
      h_z_inv_pow_k2_2m4 10 (by decide) (by decide),]
    ring_nf
    norm_num
    decide

  have h_sum_inv_0m4_part : (∑ k in ({4, 8, 12} : Finset ℤ), 1 / z ^ k ^ 2) = 3 := by
    simp [h_z_inv_pow_k2_0m4]
    simp_all [show z ^ 64 = (z ^ 8) ^ 8 by ring, show z ^ 16 = (z ^ 8) ^ 2 by ring, show z ^ 144 = (z ^ 8) ^ 18 by ring]

  have h_sum2_val : (∑ k in (Finset.Icc 1 12 : Finset ℤ), 1 / z ^ k ^ 2) = (6 : ℂ) * z ^ 7 - 3 + 3 := by
    rw [h_sum2_decomposed,
        h_sum_inv_odd_part, h_sum_inv_2m4_part, h_sum_inv_0m4_part]
    ring_nf

  have h_sum2_final : (∑ k in (Finset.Icc 1 12 : Finset ℤ), 1 / z ^ k ^ 2) = (6 : ℂ) * z ^ 7 := by
    field_simp [h_sum2_val]

  have h_product_interim : ((∑ k : ℤ in Finset.Icc 1 12, z ^ k ^ 2) * (∑ k : ℤ in Finset.Icc 1 12, 1 / z ^ k ^ 2)) = ((6 : ℂ) * z) * ((6 : ℂ) * z ^ 7) := by
    rw[h_sum1_final,h_sum2_final]

  have h_product_rearranged : ((6 : ℂ) * z) * ((6 : ℂ) * z ^ 7) = (36 : ℂ) * (z * z ^ 7) := by
    ring_nf

  have h_z_mul_z7 : z * z ^ 7 = z ^ 8 := by
    ring

  have h_product_eval : (36 : ℂ) * (z * z ^ 7) = (36 : ℂ) * 1 := by
    rw [h_z_mul_z7, h_z_pow_8]

  exact_mod_cast h_product_interim.trans (h_product_rearranged.trans <| h_product_eval )
