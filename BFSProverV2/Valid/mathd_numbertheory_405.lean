import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_405 (a b c : ℕ) (t : ℕ → ℕ) (h₀ : t 0 = 0) (h₁ : t 1 = 1)
  (h₂ : ∀ n > 1, t n = t (n - 2) + t (n - 1)) (h₃ : a ≡ 5 [MOD 16]) (h₄ : b ≡ 10 [MOD 16])
  (h₅ : c ≡ 15 [MOD 16]) : (t a + t b + t c) % 7 = 5 := by

  have t2_val : t 2 = 1
  rw [h₂] <;> simp [*] <;> omega

  have t3_val : t 3 = 2
  simpa [h₀, h₁,t2_val] using h₂ 3 (by omega)

  have t4_val : t 4 = 3
  rw [h₂] <;> simp_all

  have t5_val : t 5 = 5
  simp_all (config := {decide := Bool.true})

  have t6_val : t 6 = 8
  simp [*, Nat.ModEq] at *

  have t7_val : t 7 = 13
  rw [h₂] <;> simp [t5_val,  t6_val]

  have t8_val : t 8 = 21
  simp_all [Nat.modEq_iff_dvd, h₂]

  have t9_val : t 9 = 34
  rw [h₂] <;> simp [t7_val,t8_val]

  have t10_val : t 10 = 55
  rw [h₂] <;> simp [*]

  have t11_val : t 11 = 89
  simp [*, Nat.add_mod, Nat.mod_mod]

  have t12_val : t 12 = 144
  simp [h₁, h₂, h₀, *]

  have t13_val : t 13 = 233
  simp [ Nat.ModEq] at* <;> try simp [*, h₂]

  have t14_val : t 14 = 377
  rw [h₂] <;> try simp [*, h₀, h₁]

  have t15_val : t 15 = 610
  simp [*, modEq_iff_dvd, h₂]

  have t16_val : t 16 = 987
  repeat' simp [h₂, *]

  have t17_val : t 17 = 1597
  rw [h₂ 17 (by decide), t15_val, t16_val, Nat.add_comm]

  have t0_mod_7 : t 0 % 7 = 0
  simp [‹t 0 = 0›]

  have t1_mod_7 : t 1 % 7 = 1
  simp [h₁]

  have t2_mod_7 : t 2 % 7 = 1
  simp [t2_val ]

  have t3_mod_7 : t 3 % 7 = 2
  simp[t3_val]

  have t4_mod_7 : t 4 % 7 = 3
  simp only [t4_val]

  have t5_mod_7 : t 5 % 7 = 5
  simp [t5_val]

  have t6_mod_7 : t 6 % 7 = 1
  simp [t6_val, Nat.add_mod ]

  have t7_mod_7 : t 7 % 7 = 6
  norm_num [t7_val ]

  have t8_mod_7 : t 8 % 7 = 0
  simp [t8_val, Nat.add_mod, Nat.mod_mod]

  have t9_mod_7 : t 9 % 7 = 6
  simp (config := {decide:=true}) [t9_val]

  have t10_mod_7 : t 10 % 7 = 6
  simp [t10_val]

  have t11_mod_7 : t 11 % 7 = 5
  norm_num[t11_val]

  have t12_mod_7 : t 12 % 7 = 4
  simp [t12_val, Nat.mod_add_mod]

  have t13_mod_7 : t 13 % 7 = 2
  norm_num [t13_val]

  have t14_mod_7 : t 14 % 7 = 6
  simp [t14_val]

  have t15_mod_7 : t 15 % 7 = 1
  simp [t15_val]

  have t16_mod_7 : t 16 % 7 = 0
  simp [t16_val ]

  have t17_mod_7 : t 17 % 7 = 1
  norm_num [t17_val,Nat.mod_add_mod]

  have t_mod_7_period_start_0 : t 16 % 7 = t 0 % 7
  simp_rw [t16_mod_7,t0_mod_7]

  have t_mod_7_period_start_1 : t 17 % 7 = t 1 % 7
  norm_num [*, add_comm,
  add_left_comm, add_assoc]

  have t_rec_mod_7 : ∀ n > 1, t n % 7 = (t (n - 2) % 7 + t (n - 1) % 7) % 7
  exact fun  n hn  ↦ by
          { simp [h₂ n hn, Nat.add_mod, Nat.mod_mod] }

  have t_mod_7_periodic : ∀ n, t (n + 16) % 7 = t n % 7
  intro n_base
  induction' n_base using Nat.twoStepInduction with n ih ih'
  rw [Nat.add_comm, t_mod_7_period_start_0]
  simp[t_rec_mod_7, t_mod_7_period_start_0, t_mod_7_period_start_1]
  norm_num (config := {decide := true}) [h₀, h₁, h₂, t2_mod_7, t3_mod_7, t4_mod_7, t5_mod_7, t6_mod_7,
    t7_mod_7, t8_mod_7, t9_mod_7, t10_mod_7, t11_mod_7, t12_mod_7, t13_mod_7, t14_mod_7,
    t15_mod_7, t16_mod_7, t17_mod_7]
  simp_arith [t_rec_mod_7, ih, ih']
  simp [ ih, ih',
        Nat.add_mod, Nat.mul_mod,
        t_mod_7_period_start_0, t_mod_7_period_start_1, t_rec_mod_7]

  have t_mod_equiv_of_nat_mod_equiv : ∀ m n, m ≡ n [MOD 16] → t m % 7 = t n % 7
  intro m n h
  have h1: m % 16 = n % 16 := by exact_mod_cast h
  have ht : ∀ k, t (k % 16) % 7 = t k %7
  intro k
  rw [←Nat.mod_add_div k 16]
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  simp [ Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
  have j : 16 * (k / 16) = (k / 16) * 16 := by ring
  rw [mul_comm]
  let t := k % 16
  rw [add_comm]
  apply Eq.symm
  clear h h1 j
  induction' (k / 16 : ℕ) with i hi
  simp [zero_add, zero_mul]
  rw [add_mul]
  have hil := t_mod_7_periodic ((i * 16 + k % 16))
  convert hil using 1 <;> ring_nf
  simp [hi]
  rw [← ht m , ← ht n, h1]

  have ta_mod_7_eq_t5_mod_7 : t a % 7 = t 5 % 7
  exact t_mod_equiv_of_nat_mod_equiv a 5 h₃

  have tb_mod_7_eq_t10_mod_7 : t b % 7 = t 10 % 7
  exact t_mod_equiv_of_nat_mod_equiv b 10 h₄

  have tc_mod_7_eq_t15_mod_7 : t c % 7 = t 15 % 7
  exact t_mod_equiv_of_nat_mod_equiv c 15 h₅

  have ta_mod_7 : t a % 7 = 5
  simp [ta_mod_7_eq_t5_mod_7, t5_mod_7]

  have tb_mod_7 : t b % 7 = 6
  rw [tb_mod_7_eq_t10_mod_7 , t10_mod_7]

  have tc_mod_7 : t c % 7 = 1
  rw [tc_mod_7_eq_t15_mod_7, t15_mod_7]

  have sum_mod_distrib : (t a + t b + t c) % 7 = (t a % 7 + t b % 7 + t c % 7) % 7
  simp [Nat.add_mod]

  have sum_mod_subst : (t a + t b + t c) % 7 = (5 + 6 + 1) % 7
  rw [sum_mod_distrib, ta_mod_7, tb_mod_7, tc_mod_7]

  have sum_val : (5 : ℕ) + 6 + 1 = 12
  norm_num

  have final_sum_mod : (t a + t b + t c) % 7 = 12 % 7
  rw [sum_mod_subst]

  have final_calc : (12 : ℕ) % 7 = 5
  norm_num

  exact final_calc ▸ final_sum_mod
