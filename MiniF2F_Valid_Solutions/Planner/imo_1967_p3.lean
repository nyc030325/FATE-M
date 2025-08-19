import Mathlib
import Aesop

open BigOperators Real Nat Topology Int

set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem imo_1967_p3 (k m n : ℕ) (c : ℕ → ℕ) (h₀ : 0 < k ∧ 0 < m ∧ 0 < n)
  (h₁ : ∀ s, c s = s * (s + 1)) (h₂ : Nat.Prime (k + m + 1)) (h₃ : n + 1 < k + m + 1) :
  (∏ i in Finset.Icc 1 n, c i) ∣ (∏ i in Finset.Icc 1 n, (c (m + i) - c k)) := by

  have lhs_eq : (∏ i in (Finset.Icc 1 n : Finset ℕ), (c i)) = (∏ i in (Finset.Icc 1 n : Finset ℕ), (i * (i + 1))) := by
    simp only [h₁, Finset.Icc, Finset.prod]

  have lhs_split : (∏ i in (Finset.Icc 1 n : Finset ℕ), (i * (i + 1))) = (∏ i in (Finset.Icc 1 n : Finset ℕ), i) * (∏ i in (Finset.Icc 1 n : Finset ℕ), (i + 1)) := by
    try rw [Finset.prod_mul_distrib]

  have prod_i_is_n_factorial : (∏ i in (Finset.Icc 1 n : Finset ℕ), i) = (n)! := by
    clear h₀ h₁ h₂ lhs_eq lhs_split
    simp [← @Nat.Ico_succ_right]

  have prod_i_plus_1_is_n_plus_1_factorial : (∏ i in (Finset.Icc 1 n : Finset ℕ), (i + 1)) = (n + 1)! := by
    clear h₃ h₂ h₁ h₀ lhs_eq lhs_split prod_i_is_n_factorial
    induction n <;> simp_all [Nat.factorial]
    rw [Finset.prod_Icc_succ_top] <;> simp [add_mul]
    simp [Nat.mul_add, *, mul_comm, mul_left_comm]

  have lhs_eq_factorials : (∏ i in (Finset.Icc 1 n : Finset ℕ), (c i)) = (n)! * (n + 1)! := by
    simp only [lhs_eq, lhs_split, prod_i_is_n_factorial, prod_i_plus_1_is_n_plus_1_factorial]

  have c_strictly_mono : ∀ {s₁ s₂ : ℕ}, 0 < s₁ → 0 < s₂ → (s₁ < s₂ ↔ c s₁ < c s₂) := by
    simp [(h₁), Nat.lt_add_one_iff]
    intro s₁  s₂  hs₁ hs₂
    constructor <;> intro lhs <;> nlinarith [lhs, hs₁, hs₂]

  have rhs_is_zero_if_term_is_zero : k > m → (∏ i in (Finset.Icc 1 n : Finset ℕ), (c (m + i) - c k)) = 0 := by
    intro k_gt_m
    by_contra prod_ne_zero
    simp [Finset.prod_eq_zero_iff, h₁] at prod_ne_zero
    refine' prod_ne_zero 1 (by simp) (by omega) _
    apply Nat.sub_eq_zero_of_le
    try nlinarith only [k_gt_m]

  have lhs_pos : 0 < (∏ i in (Finset.Icc 1 n : Finset ℕ), (c i)) := by
    simp [lhs_eq_factorials, factorial_pos]

  have trivial_case_divides : k > m → (∏ i in (Finset.Icc 1 n : Finset ℕ), (c i)) ∣ (∏ i in (Finset.Icc 1 n : Finset ℕ), (c (m + i) - c k)) := by
    intro k_gt_m
    simp [ rhs_is_zero_if_term_is_zero  k_gt_m ]  at *

  have term_factorization : k ≤ m → (∀ i ∈ (Finset.Icc 1 n : Finset ℕ), c (m + i) - c k = (m + i - k) * (m + i + k + 1)) := by
    intro k_le_m
    intros i i_in
    rw [h₁, h₁, Nat.sub_mul]
    zify [Nat.mul_add, Nat.add_mul]
    congr 1 <;>
    ring_nf <;>
    omega

  have rhs_factorization : k ≤ m → (∏ i in (Finset.Icc 1 n : Finset ℕ), (c (m + i) - c k)) = (∏ i in (Finset.Icc 1 n : Finset ℕ), (m + i - k)) * (∏ i in (Finset.Icc 1 n : Finset ℕ), (m + i + k + 1)) := by
    intros k_le_m
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl (term_factorization k_le_m)

  have h_prod_reorder : k ≤ m → (∏ i in (Finset.Icc 1 n : Finset ℕ), (m + i - k)) = (∏ i in (Finset.Icc 1 n : Finset ℕ), ((m - k) + i)) := by
    intro k_le_m
    apply Finset.prod_congr rfl
    intro i i_in
    omega

  have P1_def : k ≤ m → (∏ i in (Finset.Icc 1 n : Finset ℕ), ((m - k) + i)) = ∏ j in (Finset.Icc (m - k + 1) (m - k + n) : Finset ℕ), j := by
    intro k_le_m
    first | rw [Nat.add_comm] | rw [Nat.add_comm m]
    let start := 1 + (m - k)
    have first_e : Finset.Icc (1 + (m - k)) (m - k + n) = (Finset.Icc 1 n).image (fun i ↦ m - k + i)
    apply Finset.ext
    intro a
    rw [Finset.mem_image]
    constructor
    simp_rw [Finset.mem_Icc]
    refine' fun h ↦ ⟨a - (m - k), ⟨by omega, by omega⟩, by omega⟩
    rintro ⟨s, s_in, s_def⟩
    rw [← s_def]
    refine Finset.mem_Icc.mpr ⟨?lb, ?ub⟩
    rw [add_comm]
    apply Nat.add_le_add_left
    exact (Finset.mem_Icc.mp s_in).1
    refine Nat.add_le_add_left ?h' (m - k)  <;>
    (
        rw [Finset.mem_Icc] at s_in
        exact s_in.2
    )
    rw [first_e, Finset.prod_image]
    intro x hx y hy
    omega

  have h_assoc_term : k ≤ m → ∏ j in (Finset.Icc (m - k + 1) (m - k + n) : Finset ℕ), j = ∏ j in (Finset.Icc (m + 1 - k) (m + n - k) : Finset ℕ), j := by
    rw [add_comm m 1, add_comm m n]
    intro _
    congr 1
    congr 1 <;> (try (rw [add_comm]; omega))

  have P1_is_prod_consecutive_goal1 : k ≤ m → (∏ j in (Finset.Icc 1 (m - k) : Finset ℕ), j) = (m - k)! := by
    intro hklm
    clear hklm
    let delta : ℕ := m - k
    symm
    rw [← Nat.Ico_succ_right]
    symm
    rewrite [Finset.prod_Ico_id_eq_factorial]
    rfl

  have P1_is_prod_consecutive_goal2 : k ≤ m → (∏ j in (Finset.Icc 1 (m + n - k) : Finset ℕ), j) = (m + n - k)! := by
    intro hkm
    clear hkm
    induction m + n - k
    simp
    simp [Nat.factorial, mul_comm]
    all_goals try simp [Finset.prod_Icc_succ_top, ‹_›]

  have P1_is_prod_consecutive_goal3 : k ≤ m → (∏ j in (Finset.Icc (m + 1 - k) (m + n - k) : Finset ℕ), j) * (∏ j in (Finset.Icc 1 (m - k) : Finset ℕ), j) = (∏ j in (Finset.Icc 1 (m + n - k) : Finset ℕ), j) := by
    intro k_le_m
    symm
    rw [mul_comm]
    rw [← Finset.prod_union]
    have goal_set : Finset.Icc 1 (m + n - k) = (Finset.Icc 1 (m - k)) ∪ (Finset.Icc (m + 1 - k) (m + n - k))
    symm
    set P2 := ∏ j ∈ Finset.Icc (m + 1 - k) (m + n - k), j with P2_def
    clear h_assoc_term P1_def P1_is_prod_consecutive_goal1 P1_is_prod_consecutive_goal2
    let delta : ℕ := m - k
    have h₁ : m - k = m + 1 - k - 1 := by omega
    rw [h₁]
    have h₂ : m + 1 - k ≤ m + n - k := by omega
    apply Finset.ext
    intro i
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
    omega
    rw [goal_set]
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    rw [Finset.mem_Icc] at *
    by_contra hab
    rcases ha with ⟨ha₁, ha₂⟩
    let P1 := ∏ j ∈ Finset.Icc (m + 1 - k) (m + n - k), j
    have left_ineq_goal : m + n - k + 1 ≤ m + n + 1
    valid
    have right_ineq_goal := Nat.add_le_add_right hb.2 1
    apply Nat.not_lt.mpr right_ineq_goal
    omega

  have P1_is_prod_consecutive_goal4 : k ≤ m → (∏ j in (Finset.Icc (m + 1 - k) (m + n - k) : Finset ℕ), j) * (m - k)! = (m + n - k)! := by
    intro h
    rw [←P1_is_prod_consecutive_goal1 h, ←P1_is_prod_consecutive_goal2 h,  P1_is_prod_consecutive_goal3 h]

  have P1_is_prod_consecutive : k ≤ m → (∏ j in (Finset.Icc (m + 1 - k) (m + n - k) : Finset ℕ), j) = (m + n - k)! / (m - k)! := by
    all_goals intro valid; symm; rw [← P1_is_prod_consecutive_goal4 valid]
    apply Nat.mul_div_cancel
    apply Nat.factorial_pos

  have P1_is_div_of_factorials : k ≤ m → (∏ i in (Finset.Icc 1 n : Finset ℕ), (m + i - k)) = (m + n - k)! / (m - k)! := by
    intro habs
    rw [h_prod_reorder habs,P1_def habs,h_assoc_term habs,P1_is_prod_consecutive habs  ]

  have quotient_is_choose : k ≤ m → (n)! * Nat.choose (m + n - k) n = (m + n - k)! / (m - k)! := by
    intro k_le_m
    replace rhs := P1_is_div_of_factorials k_le_m
    have := Nat.add_sub_of_le k_le_m
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    rewrite [Nat.descFactorial_eq_div]
    congr 1
    have this2:m + n - k - n  = m - k := by omega
    rw [this2]
    apply Nat.le_sub_of_add_le
    omega

  have n_factorial_dvd_P1 : k ≤ m → (n)! ∣ (∏ i in (Finset.Icc 1 n : Finset ℕ), (m + i - k)) := by
    intro h
    rw [P1_is_div_of_factorials h]
    rw [ ← quotient_is_choose h]
    apply dvd_mul_right

  have P2_def : (∏ i in (Finset.Icc 1 n : Finset ℕ), (m + i + k + 1)) = (∏ i in (Finset.Icc 1 n : Finset ℕ), ((k + m + 1) + i)) := by
    congr 1 with i
    ac_rfl

  have P2_prod_equiv : (∏ i in (Finset.Icc 1 n : Finset ℕ), ((k + m + 1) + i)) = (∏ j in (Finset.Icc ((k + m + 1) + 1) ((k + m + 1) + n) : Finset ℕ), j) := by
    clear P2_def
    clear n_factorial_dvd_P1 P1_is_div_of_factorials quotient_is_choose
                    P1_is_prod_consecutive
                    P1_is_prod_consecutive_goal4 P1_is_prod_consecutive_goal3 h_assoc_term
                    h_prod_reorder term_factorization rhs_factorization trivial_case_divides
                    c_strictly_mono lhs_pos lhs_eq rhs_is_zero_if_term_is_zero
    clear P1_def P1_is_prod_consecutive_goal1 P1_is_prod_consecutive_goal2 lhs_eq_factorials prod_i_plus_1_is_n_plus_1_factorial prod_i_is_n_factorial lhs_split
    nth_rw 1 [Finset.prod_eq_multiset_prod]
    generalize hk : k + m + 1 = t
    rw [Finset.prod_eq_multiset_prod]
    rw [add_comm] at hk
    simp [Finset.Icc, Multiset.map]
    simp [LocallyFiniteOrder.finsetIcc, ← hk]

  have choose_definition_simplified : Nat.choose ((k + m + 1) + n) n = ((k + m + 1) + n)! / ((n)! * (k + m + 1)!) := by
    rw [Nat.choose_eq_factorial_div_factorial (by omega)]
    simp [Nat.add_sub_cancel]

  have rhs_is_common_form : (n)! * Nat.choose ((k + m + 1) + n) n = ((k + m + 1) + n)! / (k + m + 1)! := by
    rw [choose_definition_simplified]
    rewrite [← Nat.mul_div_assoc]
    apply Nat.mul_div_mul_left
    try apply Nat.factorial_pos
    rw [mul_comm]
    have h₁' : 0 < k + m + 1 + n := by omega
    apply Nat.factorial_mul_factorial_dvd_factorial_add

  have p_factorial_as_prod : (k + m + 1)! = ∏ j in Finset.Icc 1 (k + m + 1), j := by
    symm
    apply symm
    rw [Finset.prod_Icc_succ_top]
    symm
    rw [factorial_succ]
    revert h₂
    intros P
    symm
    rw [mul_comm]
    symm
    congr
    rw [←Nat.Ico_succ_right]
    apply Finset.prod_Ico_id_eq_factorial
    simp [h₀.1, h₀.2.1]

  have p_plus_n_factorial_as_prod : ((k + m + 1) + n)! = ∏ j in Finset.Icc 1 ((k + m + 1) + n), j := by
    symm
    generalize (k + m + 1 + n : ℕ) = N
    induction N <;> simp [Finset.prod_Icc_succ_top, factorial]
    simp_all only [Nat.mul_comm, implies_true]

  have prod_union_of_intervals : (∏ j in Finset.Icc 1 (k + m + 1), j) * (∏ j in Finset.Icc ((k + m + 1) + 1) ((k + m + 1) + n), j) = ∏ j in Finset.Icc 1 ((k + m + 1) + n), j := by
    symm
    rw [← Finset.prod_union]
    congr
    ext i
    rw [Finset.mem_union]
      <;> simp [Nat.lt_succ_iff]
      <;> omega
    apply Finset.disjoint_iff_ne.mpr
    intros a ha b hb
    rw [Finset.mem_Icc] at *
    linarith

  have lhs_times_factorial : (∏ j in (Finset.Icc ((k + m + 1) + 1) ((k + m + 1) + n) : Finset ℕ), j) * (k + m + 1)! = ((k + m + 1) + n)! := by
    rw [p_factorial_as_prod, p_plus_n_factorial_as_prod, mul_comm, prod_union_of_intervals]

  have P2_eq_binom_times_factorial : (∏ j in (Finset.Icc ((k + m + 1) + 1) ((k + m + 1) + n) : Finset ℕ), j) = (n)! * Nat.choose ((k + m + 1) + n) n := by
    rw [rhs_is_common_form]
    apply Nat.eq_div_of_mul_eq_left
    try apply (Nat.factorial_ne_zero (k + m + 1))
    exact lhs_times_factorial

  have p_coprime_n_plus_1 : Nat.Coprime (k + m + 1) (n + 1) := by
    apply Nat.coprime_of_lt_prime _ _ h₂ <;> linarith

  have binom_identity : (n + 1) * Nat.choose ((k + m + 1) + n) (n + 1) = (k + m + 1) * Nat.choose ((k + m + 1) + n) n := by
    rw [Nat.mul_comm, Nat.mul_comm (k + m + 1)]
    rw [Nat.choose_succ_right_eq, add_comm (k + m + 1)]
    simp

  have n_plus_1_dvd_binom : (n + 1) ∣ Nat.choose ((k + m + 1) + n) n := by
    have b : (n + 1) ∣ (k + m + 1) * (k + m + 1 + n).choose n := by rw [← binom_identity]; exact dvd_mul_right (n + 1) ((k + m + 1 + n).choose (n + 1))
    apply @Nat.Coprime.dvd_of_dvd_mul_right (n + 1) (k + m + 1)
    by_contra h
    revert p_coprime_n_plus_1
    intro h'
    apply h
    exact h'.symm
    rw [mul_comm] at b
    exact b

  have n_plus_1_factorial_dvd_P2 : (n + 1)! ∣ (∏ i in (Finset.Icc 1 n : Finset ℕ), (m + i + k + 1)) := by
    have n_factorial_def: (n + 1)! =  (n + 1) * n ! := by simp [factorial]
    rw [n_factorial_def]
    simp [P2_def, P2_prod_equiv, P2_eq_binom_times_factorial, n_plus_1_dvd_binom]
    rw [mul_comm]
    apply Nat.mul_dvd_mul_left
    exact n_plus_1_dvd_binom

  have main_case_divides : k ≤ m → (∏ i in (Finset.Icc 1 n : Finset ℕ), (c i)) ∣ (∏ i in (Finset.Icc 1 n : Finset ℕ), (c (m + i) - c k)) := by
    intro h''
    rw [lhs_eq_factorials]
    rw [rhs_factorization h'']
    apply mul_dvd_mul (n_factorial_dvd_P1 h'') (n_plus_1_factorial_dvd_P2)

  by_cases km_le_m : k > m
  exact trivial_case_divides km_le_m
  exact main_case_divides (by omega)
