import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem amc12a_2002_p21 (u : ℕ → ℕ) (h₀ : u 0 = 4) (h₁ : u 1 = 7)
    (h₂ : ∀ n ≥ 0, u (n + 2) = (u n + u (n + 1)) % 10) :
    ∀ n, (∑ k in Finset.range n, u k) > 10000 → 1999 ≤ n := by

  have h_u_2 : u 2 = 1 := by
    simp_all_arith [h₁]

  have h_u_3 : u 3 = 8 := by
    simp_all [Fin.val_add]

  have h_u_4 : u 4 = 9 := by
    simp [Nat.add_mod, h₂, h₀, h₁, h_u_2, h_u_3]

  have h_u_5 : u 5 = 7 := by
    simp_all [ge_iff_le]

  have h_u_6 : u 6 = 6 := by
    simp_all [Nat.add_mod, Nat.mod_mod]

  have h_u_7 : u 7 = 3 := by
    rw [h₂ 5 (by decide )] <;> simp_all

  have h_u_8 : u 8 = 9 := by
    simp_all [(by linarith : 0 ≤ 8)]

  have h_u_9 : u 9 = 2 := by
    simp_all[ge_iff_le]

  have h_u_10 : u 10 = 1 := by
    simp (config := {decide := Bool.true})
      [h_u_9, h_u_8, h₂]

  have h_u_11 : u 11 = 3 := by
    simpa [h₁, h_u_10, h_u_9] using (h₂ 9 (by omega))

  have h_u_12 : u 12 = 4 := by
    rw [h₂] <;> simp (config := { decide := true }) [*]

  have h_u_13 : u 13 = 7 := by
    simp [h_u_12,h_u_11,h₂ ]

  have h_u_periodicity : ∀ (k : ℕ), u (k + 12) = u k := by
    intros k <;> try simp [*, h₂] <;> rfl
    induction k using Nat.twoStepInduction <;> simp_all [h₂]

  have h_period_sum : ∑ k in (Finset.range 12 : Finset ℕ), u k = 60 := by
    simp_arith [Finset.sum_range_succ, *]

  have h_prefix_sums_S0 : ∑ k in (Finset.range 0 : Finset ℕ), u k = 0 := by
    simp [h₀]
            <;> rfl

  have h_prefix_sums_S1 : ∑ k in (Finset.range 1 : Finset ℕ), u k = 4 := by
    rw [Finset.sum_range_succ, h_prefix_sums_S0] <;> simp [h₀]

  have h_prefix_sums_S2 : ∑ k in (Finset.range 2 : Finset ℕ), u k = 11 := by
    simp_all [Finset.sum_range_succ]

  have h_prefix_sums_S3 : ∑ k in (Finset.range 3 : Finset ℕ), u k = 12 := by
    norm_num  [Finset.sum_range_succ , h₀, h₁, h₂]

  have h_prefix_sums_S4 : ∑ k in (Finset.range 4 : Finset ℕ), u k = 20 := by
    simp [Finset.sum_range_succ, h_prefix_sums_S3,h_u_3]

  have h_prefix_sums_S5 : ∑ k in (Finset.range 5 : Finset ℕ), u k = 29 := by
    any_goals
      simp_all_arith [Finset.sum_range_succ]

  have h_prefix_sums_S6 : ∑ k in (Finset.range 6 : Finset ℕ), u k = 36 := by
    norm_num [Finset.sum_range_succ, *]

  have h_prefix_sums_S7 : ∑ k in (Finset.range 7 : Finset ℕ), u k = 42 := by
    any_goals simp_all_arith [ Finset.sum_range_succ]

  have h_prefix_sums_S8 : ∑ k in (Finset.range 8 : Finset ℕ), u k = 45 := by
    repeat erw [Finset.sum_range_succ] <;> simp_all

  have h_prefix_sums_S9 : ∑ k in (Finset.range 9 : Finset ℕ), u k = 54 := by
    all_goals simp_all_arith [Finset.sum_range_succ]

  have h_prefix_sums_S10 : ∑ k in (Finset.range 10 : Finset ℕ), u k = 56 := by
    all_goals simp_all  [Finset.sum_range_succ]

  have h_prefix_sums_S11 : ∑ k in (Finset.range 11 : Finset ℕ), u k = 57 := by
    all_goals simp [ Finset.sum_range_succ, *]

  have h_u_periodicity_general : ∀ (i k : ℕ), u (i * 12 + k) = u k := by
    refine' fun i k => _
    induction i generalizing k <;>
      try simp_all [Nat.succ_mul, h_u_periodicity]
    <;> omega
    simp [add_mul, add_assoc, h_u_periodicity]
    simp_all [add_comm, h_u_periodicity] <;> omega

  have h_sum_of_shifted_block : ∀ (q : ℕ), ∑ k in (Finset.range 12 : Finset ℕ), u (q * 12 + k) = ∑ k in (Finset.range 12 : Finset ℕ), u k := by
    simp (config := {decide := true}) [h_u_periodicity_general _, h_period_sum]

  have h_sum_multiple_periods_inductive_step : ∀ (q : ℕ), ∑ k in (Finset.range ((q + 1) * 12) : Finset ℕ), u k = (∑ k in (Finset.range (q * 12) : Finset ℕ), u k) + (∑ k in (Finset.range 12 : Finset ℕ), u (q * 12 + k)) := by
    simp [Nat.add_mul, Finset.sum_range_add]

  have h_sum_multiple_periods : ∀ (q : ℕ), ∑ k in (Finset.range (q * 12) : Finset ℕ), u k = q * ∑ k in (Finset.range 12 : Finset ℕ), u k := by
    intros q
    induction' q with q _ ihq <;> try simp_all_arith [Finset.sum_range_succ, h_sum_of_shifted_block]

  have h_sum_remainder_eq_sum_unshifted : ∀ (n : ℕ), ∑ k in (Finset.range (n % 12) : Finset ℕ), u ((n / 12) * 12 + k) = ∑ k in (Finset.range (n % 12) : Finset ℕ), u k := by
    any_goals aesop (add simp [h_u_periodicity_general])

  have h_sum_decomposition : ∀ (n : ℕ), ∑ k in (Finset.range n : Finset ℕ), u k = (n / 12) * (∑ k in (Finset.range 12 : Finset ℕ), u k) + ∑ k in (Finset.range (n % 12) : Finset ℕ), u k := by
    intro n
    set q := n / 12
    let r := n % 12
    nth_rw 1 [show n = q * 12  + n % 12 by  omega ]
    rw [Finset.sum_range_add, h_sum_multiple_periods ]
    rw [h_sum_remainder_eq_sum_unshifted n ]

  have h_sum_formula : ∀ (n : ℕ), ∑ k in (Finset.range n : Finset ℕ), u k = (n / 12) * 60 + ∑ k in (Finset.range (n % 12) : Finset ℕ), u k := by
    convert h_sum_decomposition  <;> {try simp [*]}

  have h_remainder_sum_le_57 : ∀ (n : ℕ), ∑ k in (Finset.range (n % 12) : Finset ℕ), u k ≤ 57 := by
    intro n     <;> have h₁ : n % 12 < 12 := Nat.mod_lt n (by norm_num) <;> interval_cases h₁₂ : n % 12 <;> norm_num [Finset.sum_range_succ, * ]

  have h_div_60_ge_bound : ∀ (n : ℕ), (∑ k in (Finset.range n : Finset ℕ), u k > 10000) → (n / 12) * 60 ≥ 10001 - ∑ k in (Finset.range (n % 12) : Finset ℕ), u k := by
    case _ =>
            intro n Heq
            have H₆ := h_sum_formula n
            omega

  have h_div_60_ge_9944 : ∀ (n : ℕ), (∑ k in (Finset.range n : Finset ℕ), u k > 10000) → (n / 12) * 60 ≥ 9944 := by
    exact fun n assumption_h_n => by
    { have h_lower_bound := h_div_60_ge_bound n assumption_h_n
      have periodicity_imply_ge_lower_bound  := h_u_periodicity
      have remainder_sum_le_57  := h_remainder_sum_le_57 n
      omega
    }

  have h_div_ge_166 : ∀ (n : ℕ), (∑ k in (Finset.range n : Finset ℕ), u k > 10000) → 166 ≤ n / 12 := by
    refine fun n summation_condition => by have h_geq := h_div_60_ge_9944 n summation_condition; omega

  have h_remainder_sum_gt_40_if_div_166 : ∀ (n : ℕ), (∑ k in (Finset.range n : Finset ℕ), u k > 10000) → n / 12 = 166 → ∑ k in (Finset.range (n % 12) : Finset ℕ), u k > 40 := by
    refine' fun n n_n_a n_n_b => _
    have := h_sum_formula n
    linarith [h_div_60_ge_9944 n n_n_a,Nat.mod_lt n (show 0 < 12 by norm_num1), this]

  have h_mod_ge_7_if_sum_gt_40 : ∀ (r : ℕ), r < 12 → (∑ k in (Finset.range r : Finset ℕ), u k > 40) → 7 ≤ r := by
    intro r hr_sum
    interval_cases r <;> simp (config := {decide := true }) [Finset.sum_range_succ'] <;>
      omega

  have h_mod_ge_7_if_div_166 : ∀ (n : ℕ), (∑ k in (Finset.range n : Finset ℕ), u k > 10000) → n / 12 = 166 → 7 ≤ n % 12 := by
    exact fun n bound div_eq  => h_mod_ge_7_if_sum_gt_40 (n % 12) (by omega) (h_remainder_sum_gt_40_if_div_166 n bound div_eq)

  have h_n_ge_1999_if_div_166 : ∀ (n : ℕ), n / 12 = 166 → 7 ≤ n % 12 → 1999 ≤ n := by
    exact  fun n h_div_166  h_mod_7 => by
          omega

  have h_n_ge_2004_if_div_ge_167 : ∀ (n : ℕ), 167 ≤ n / 12 → 2004 ≤ n := by
    exact λ n h => by omega

  have h_n_ge_1999_if_div_ge_167 : ∀ (n : ℕ), 167 ≤ n / 12 → 1999 ≤ n := by
    exact fun n div_ge_167  =>  by omega

  intro n h_blocks_sum_gt_10000
  have h_div_12_ge_166 : 166 ≤ n / 12 := h_div_ge_166 n h_blocks_sum_gt_10000
  have h_div_12_ge_s : 166 ≤ n / 12 := h_div_12_ge_166
  cases Nat.eq_or_lt_of_le h_div_12_ge_166 <;> solve_by_elim
