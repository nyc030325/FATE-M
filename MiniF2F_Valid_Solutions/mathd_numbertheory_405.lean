import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_405 (a b c : ℕ) (t : ℕ → ℕ) (h₀ : t 0 = 0) (h₁ : t 1 = 1)
  (h₂ : ∀ n > 1, t n = t (n - 2) + t (n - 1)) (h₃ : a ≡ 5 [MOD 16]) (h₄ : b ≡ 10 [MOD 16])
  (h₅ : c ≡ 15 [MOD 16]) : (t a + t b + t c) % 7 = 5 := by

  have t2_val : t 2 = 1
  rw_mod_cast [h₂ 2 <| by simp] <;> simp_all

  have t3_val : t 3 = 2
  simp_all [Nat.ModEq, t2_val, h₀, h₁, h₂]

  have t4_val : t 4 = 3
  focus try simp_all [Nat.ModEq]

  have t5_val : t 5 = 5
  focus repeat' simp_all [Nat.ModEq]

  have t6_val : t 6 = 8
  focus simp_all [Nat.ModEq]

  have t7_val : t 7 = 13
  focus simp [*, Eq.symm t6_val, h₂ 7 <| by norm_num]

  have t8_val : t 8 = 21
  focus simp [t7_val, t6_val, h₂, h₁, h₀, Nat.add]

  have t9_val : t 9 = 34
  focus simpa [h₀, h₁, h₂] using Nat.add_mod (5 : ℕ) ((10 : ℕ) : ℕ) 16

  have t10_val : t 10 = 55
  simp [h₂ 10 (by decide), h₁, h₀, h₃, h₄, h₅, t2_val, t3_val, t4_val, t5_val,
    t6_val, t7_val, t8_val, t9_val]

  have t11_val : t 11 = 89
  simp_all [t2_val, t3_val ]

  have t12_val : t 12 = 144
  simp (config := {decide := true}) [t11_val, t10_val, h₂, Nat.add_assoc]

  have t13_val : t 13 = 233
  simp [*, eq_comm]

  have t14_val : t 14 = 377
  repeat' simp [t13_val, t12_val, h₂ 14 (by linarith)]

  have t15_val : t 15 = 610
  simp [h₀,h₁,h₂,t13_val, t14_val]

  have t16_val : t 16 = 987
  simp [*,Nat.add, h₂]

  have t17_val : t 17 = 1597
  simp [t16_val, t15_val, h₂]

  have t0_mod_7 : t 0 % 7 = 0
  simpa [h₀] using t0_mod_7

  have t1_mod_7 : t 1 % 7 = 1
  try simp[h₁]

  have t2_mod_7 : t 2 % 7 = 1
  simp [t2_val, Nat.mod]

  have t3_mod_7 : t 3 % 7 = 2
  simp [t3_val]

  have t4_mod_7 : t 4 % 7 = 3
  simp [t4_val]

  have t5_mod_7 : t 5 % 7 = 5
  simp [t5_val, Nat.add_mod, Nat.mul_mod]

  have t6_mod_7 : t 6 % 7 = 1
  simp_all only [h₁, h₂, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]

  have t7_mod_7 : t 7 % 7 = 6
  simp_all [sq]

  have t8_mod_7 : t 8 % 7 = 0
  simp [t8_val, Nat.add_mod, Nat.mod_mod]

  have t9_mod_7 : t 9 % 7 = 6
  any_goals rw [← Nat.mod_add_div (t 9) 7]; omega

  have t10_mod_7 : t 10 % 7 = 6
  norm_num [t10_val, Nat.mod_add_mod, t9_mod_7]

  have t11_mod_7 : t 11 % 7 = 5
  simp [t11_val] at *

  have t12_mod_7 : t 12 % 7 = 4
  repeat' simp [t12_val,Nat.add_mod]

  have t13_mod_7 : t 13 % 7 = 2
  case _ =>
    calc
      t 13 % 7 = (t 11 + t 12) % 7 := by rw [h₂ 13 (by omega)]
      _          = (89 + 144) % 7  := by simp [t11_val, t12_val]
      _          = 2               := by omega

  have t14_mod_7 : t 14 % 7 = 6
  simp [t14_val]

  have t15_mod_7 : t 15 % 7 = 1
  calc
    t 15 %7 = 610 %7 := by simp [t15_val]
    _  = 1                       := by omega

  have t16_mod_7 : t 16 % 7 = 0
  simp [t16_val,Nat.add_mod]

  have t17_mod_7 : t 17 % 7 = 1
  rw [t17_val]

  have t_mod_7_period_start_0 : t 16 % 7 = t 0 % 7
  simp [t0_mod_7, t16_mod_7 ]

  have t_mod_7_period_start_1 : t 17 % 7 = t 1 % 7
  simp_all only [one_ne_zero, t1_mod_7]

  have t_rec_mod_7 : ∀ n > 1, t n % 7 = (t (n - 2) % 7 + t (n - 1) % 7) % 7
  intro n n_gt_1    <;> rw [h₂ n n_gt_1] <;> (try simp [h₁]) <;> omega

  have t_mod_7_periodic : ∀ n, t (n + 16) % 7 = t n % 7
  intro n
  <;> try simp [t_mod_7_period_start_0, t_mod_7_period_start_1, t_rec_mod_7, Nat.add_mod]
  repeat (simp [t_rec_mod_7]; omega)

  have t_mod_equiv_of_nat_mod_equiv : ∀ m n, m ≡ n [MOD 16] → t m % 7 = t n % 7
  intro m n mod_eq_16
  rw [@Nat.ModEq] at mod_eq_16
  rw [← Nat.mod_add_div m 16, ← Nat.mod_add_div n 16]
  rw [mod_eq_16]
  have := @t_mod_7_periodic (n % 16)
  have help : ∀ k, t (n % 16 + 16 * k) % 7 = t (n % 16) % 7
  intro k
  induction' k with k₂ ih
  simp [this]
  simp [mul_add, ← add_assoc, t_mod_7_periodic, ih]
  rw[help,help] <;> try assumption

  have ta_mod_7_eq_t5_mod_7 : t a % 7 = t 5 % 7
  exact t_mod_equiv_of_nat_mod_equiv _ _ h₃

  have tb_mod_7_eq_t10_mod_7 : t b % 7 = t 10 % 7
  exact t_mod_equiv_of_nat_mod_equiv b 10 h₄

  have tc_mod_7_eq_t15_mod_7 : t c % 7 = t 15 % 7
  exact t_mod_equiv_of_nat_mod_equiv c 15 h₅

  have ta_mod_7 : t a % 7 = 5
  simp [ta_mod_7_eq_t5_mod_7, t5_mod_7]

  have tb_mod_7 : t b % 7 = 6
  rw [tb_mod_7_eq_t10_mod_7, t10_mod_7]

  have tc_mod_7 : t c % 7 = 1
  simp only [tc_mod_7_eq_t15_mod_7, t15_mod_7]

  have sum_mod_distrib : (t a + t b + t c) % 7 = (t a % 7 + t b % 7 + t c % 7) % 7
  simp [ Nat.add_mod, ta_mod_7, tb_mod_7, tc_mod_7 ]

  have sum_mod_subst : (t a + t b + t c) % 7 = (5 + 6 + 1) % 7
  rw [sum_mod_distrib, ta_mod_7, tb_mod_7, tc_mod_7]

  have sum_val : (5 : ℕ) + 6 + 1 = 12
  norm_num

  have final_sum_mod : (t a + t b + t c) % 7 = 12 % 7
  rw [sum_mod_subst]

  have final_calc : (12 : ℕ) % 7 = 5
  omega

  rw [final_sum_mod]
