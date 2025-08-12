import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem imo_2001_p6
  (a b c d : ℕ)
  (h₀ : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d)
  (h₁ : d < c)
  (h₂ : c < b)
  (h₃ : b < a)
  (h₄ : a * c + b * d = (b + d + a - c) * (b + d + c - a)) :
  ¬ Nat.Prime (a * b + c * d) := by

  have h_rearranged : a^2 - a * c + c^2 = b^2 + b * d + d^2 := by
    rcases h₀ with ⟨ha0, hb0, hc0, hd0⟩
    revert h₃ h₂ h₁
    intro hd hc hb
    symm at h₄
    have H := h₄
    have X := tsub_add_cancel_of_le ha0.le
    zify at *
    simp_all [sq]
    rw [← sub_eq_zero] at H
    rw [sub_eq_zero, add_comm] at H
    rw [← sub_eq_zero] at H
    ring_nf at H ⊢
    repeat rw [Int.ofNat_sub] at *
    push_cast [ha0, hb0, hc0, hd0] at *
    ring_nf at H ⊢ <;>
      nlinarith
    contrapose! H <;> norm_cast at *
    rw [Int.subNatNat_eq_coe]
    rw [← sub_eq_zero]
    ring_nf <;> simp [ha0, hb0, hc0, hd0, hd, hc, hb, H]
    have h₁ : b + d + c - a = 0 := by omega
    simp [h₁, hd.ne, hc.ne, hb.ne] <;> nlinarith
    omega
    nlinarith [ ha0.le, sq_nonneg (a - c : ℤ), hc0]

  have h_identity_factored : a * c * (b ^ 2 + b * d + d ^ 2 - (a ^ 2 - a * c + c ^ 2)) = 0 := by
    simp [mul_add, mul_comm, mul_left_comm, h_rearranged]

  have h_identity : (a * c * (b ^ 2 + b * d + d ^ 2 - (a ^ 2 - a * c + c ^ 2)) = 0) → (a * b + c * d) * (a * d + b * c) = (a * c + b * d) * (a^2 - a * c + c^2) := by
    simp [add_mul, mul_add, mul_comm, mul_assoc, mul_left_comm]
    cases h₀ <;> aesop
    nontriviality
    conv_rhs => rw [← Nat.sub_add_cancel (by nlinarith : a * c ≤ a ^ 2)]
    obtain h|r := Nat.eq_zero_or_pos a <;> obtain h|r := Nat.eq_zero_or_pos b <;> obtain h|r := Nat.eq_zero_or_pos c<;> obtain h|r := Nat.eq_zero_or_pos d <;> aesop
    simp [Nat.mul_sub_left_distrib, mul_add, mul_comm, mul_assoc, mul_left_comm]
    have g_1 := h_rearranged
    apply Eq.symm
    ring_nf at g_1 ⊢
    zify at g_1 ⊢
    apply eq_of_sub_eq_zero
    repeat rw [Nat.cast_sub]
    simp_all [mul_add, mul_comm, mul_left_comm] <;> ring_nf
    simp [mul_assoc, mul_comm, mul_left_comm] at *
    replace g_1  := congr_arg (fun x : ℤ => x * (a * c)) g_1
    ring_nf at g_1 ⊢
    first |nlinarith|abel
    simp [← add_assoc, ← add_smul]
    rw [← sub_eq_zero] at g_1 <;> try {linarith}
    first | nlinarith  | ring_nf at *
    obtain ⟨k,hk'⟩ := Nat.exists_eq_add_of_lt h₂
    revert g_1
    simp [pow_two, mul_add, mul_comm, mul_assoc, mul_left_comm]
    simp (config := { contextual := true }) [← eq_sub_iff_add_eq]
    aesop (add simp [mul_assoc, mul_comm, mul_left_comm])
    repeat rw [Nat.cast_sub]
    simp [mul_sub, mul_assoc, mul_left_comm] <;> ring
    nlinarith
    gcongr
    nlinarith
    have ha : a > 0 := by linarith
    nlinarith [mul_pos (pow_pos ha 2) (by linarith : 0 < c),pow_pos (by linarith : 0 < c) 2 ]

  have h_dvd_prod : a * b + c * d ∣ (a * c + b * d) * (a^2 - a * c + c^2) := by
    apply h_identity at h_identity_factored
    exact Dvd.intro (a * d + b * c) (by linarith)

  have h_prime_implies_dvd_cases1 : Nat.Prime (a * b + c * d) → (a * b + c * d ∣ a * c + b * d) ∨ (a * b + c * d ∣ a^2 - a * c + c^2) := by
    intro hprime
    apply (Nat.Prime.dvd_mul hprime).mp h_dvd_prod <;> simp

  have h_exists_k_and_eq1 : (a * b + c * d ∣ a^2 - a * c + c^2) → ∃ k : ℕ, a^2 - a * c + c^2 = k * (a * b + c * d) := by
    rintro h₂
    obtain ⟨k, hk⟩ := h₂
    use k <;> simp [hk,Nat.mul_comm]

  have h_exists_k_and_eq2 : (a * b + c * d ∣ a^2 - a * c + c^2) → ∃ k : ℕ, a * d + b * c = k * (a * c + b * d) := by
    intros h_dvd_left
    obtain ⟨n, hn⟩ := h_exists_k_and_eq1 h_dvd_left
    set m := a * d + b * c
    refine' ⟨n, _⟩
    revert h_identity h_identity_factored
    simp [mul_eq_mul_left_iff, *]
    aesop <;> ring_nf at *
    replace h₄ := Eq.symm h₄
    simp only [h₄, mul_assoc] at *
    nlinarith[mul_pos left right, mul_pos left_1 left_2, sq_pos_of_pos left, sq_pos_of_pos left_1]

  have h_dvd_implies_dvd : (a * b + c * d ∣ a^2 - a * c + c^2) → (a * c + b * d ∣ a * d + b * c) := by
    intros h_exists_k_and_eq1
    cases h_exists_k_and_eq2 h_exists_k_and_eq1 <;> aesop

  have h_prime_implies_dvd_cases2 : Nat.Prime (a * b + c * d) → (a * b + c * d ∣ a * c + b * d) ∨ (a * c + b * d ∣ a * d + b * c) := by
    intro h8
    classical
      aesop (add simp [or_iff_not_imp_left])

  have h_pos_ac_bd : 0 < a * c + b * d := by
    nlinarith[h₀.left, h₀.right.right.right, h₁.le, h₂.le, h₃.le ]

  have h_pos_S : 0 < a * d + b * c := by
    nlinarith!

  have h_case1_implies_le : (a * b + c * d ∣ a * c + b * d) → a * b + c * d ≤ a * c + b * d := by
    intro h_dvd  <;> apply Nat.le_of_dvd <;> aesop

  have h_equality1 : (a - d) * (b - c) = a * b + c * d - a * c - b * d := by
    zify [h₁.le,h₂.le,h₃.le]
    cases' h₀ with h_a_pos h_b_pos h_c_pos h_d_pos
    repeat rw [Nat.cast_sub]
    push_cast <;> ring_nf <;> nlinarith
    rcases h_b_pos with ⟨h_b_pos,h_c_pos,h_d_pos⟩
    nlinarith
    apply Nat.le_sub_of_add_le
    nlinarith [mul_pos h_b_pos.left h_b_pos.right.left, h_b_pos.right.right]
    try apply le_of_lt
    linarith[h₁, h₂, h₃]

  have h_inequality1_rearranged : a * b + c * d ≤ a * c + b * d ↔ (a - d) * (b - c) ≤ 0 := by
    rw [h_equality1]
    omega

  have h_contradiction1 : 0 < (a - d) * (b - c) := by
    apply Nat.mul_pos
    apply Nat.sub_pos_of_lt
    linarith
    exact Nat.zero_lt_sub_of_lt h₂

  have h_case2_implies_le : (a * c + b * d ∣ a * d + b * c) → a * c + b * d ≤ a * d + b * c := by
    intro h_dvd_2
    exact Nat.le_of_dvd h_pos_S h_dvd_2

  have h_equality2 : (c - d) * (a - b) = a * c + b * d - a * d - b * c := by
    zify[h₀.1, h₀.2.1, h₀.2.2.1, h₁.le, h₂.le, h₃.le]
    zify at h_equality1
    simp [sub_mul, mul_sub, mul_comm, mul_assoc, mul_left_comm]
    repeat rw [Int.ofNat_sub]; ring
    simp only [Nat.cast_add, Nat.cast_mul]
    ring
    nlinarith
    rcases h₀ with ⟨h_a_pos, h_b_pos, h_c_pos, h_d_pos⟩
    let S := a * d + b * c
    rw [Nat.le_sub_iff_add_le] <;> nlinarith

  have h_inequality2_rearranged : a * c + b * d ≤ a * d + b * c ↔ (c - d) * (a - b) ≤ 0 := by
    simp only [h_equality2]
    omega

  have h_contradiction2 : 0 < (c - d) * (a - b) := by
    apply Nat.mul_pos <;> apply Nat.sub_pos_of_lt <;> try linarith

  have h_not_dvd_case2 : ¬ (a * b + c * d ∣ a * c + b * d) := by
    first | omega | aesop

  have h_not_dvd_case1 : ¬ (a * c + b * d ∣ a * d + b * c) := by
    first | omega | rw [Nat.dvd_iff_mod_eq_zero]

  have h_absurd_if_prime : Nat.Prime (a * b + c * d) → False := by
    intro h_wlog_prime <;>
      simp_all [or_iff_not_imp_left]

  tauto