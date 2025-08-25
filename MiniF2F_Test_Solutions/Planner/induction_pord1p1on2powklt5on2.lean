import Mathlib
import Aesop

open BigOperators Real Nat Topology Int

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem induction_pord1p1on2powklt5on2
  (n : ℕ)
  (h₀ : 0 < n) :
  ∏ k in Finset.Icc 1 n, (1 + (1:ℝ) / 2^k) < 5 / 2 := by

  have h_n_ge_2_lemma : ∀ n : ℕ, 2 ≤ n → (∏ k in (Finset.Icc 1 n : Finset ℕ), (1 + (1:ℝ) / 2^k)) ≤ (5/2) * (1 - 1/2^n) := by
    intro y hem
    induction' hem with z h
    norm_num [pow_succ,Finset.Icc]
    dsimp [LocallyFiniteOrder.finsetIcc] <;> norm_num [add_comm,mul_comm,mul_add,add_mul]
    norm_num [List.map,List.range',Nat.pow_succ,List.prod_cons,List.prod_nil,one_add_one_eq_two]
    rw [Finset.prod_Icc_succ_top,mul_comm] <;> try linarith
    cases z<;> norm_num at h ⊢
    aesop (add simp [Finset.prod_Icc_succ_top,add_comm])
    ring_nf at *
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1/2) n_1,pow_pos (by norm_num : (0 : ℝ) < 1/4) n_1]

  have h_final_inequality (n : ℕ) (h_n_pos : 0 < n) : (5/2 : ℝ) * (1 - 1/2^n) < 5/2 := by
    cases' n with n <;> simp_all [-one_div,pow_succ] <;> norm_num

  rcases em (2 ≤ n) with (h_n_ge_2 | h_n_lt_2)
  have h_almost_done := h_n_ge_2_lemma n h_n_ge_2
  linarith [h_final_inequality n h₀ ,h_almost_done]
  interval_cases n <;> norm_num at * <;> linarith
