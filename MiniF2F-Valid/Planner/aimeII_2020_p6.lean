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

theorem aimeII_2020_p6 (t : ℕ → ℚ) (h₀ : t 1 = 20) (h₁ : t 2 = 21)
  (h₂ : ∀ n ≥ 3, t n = (5 * t (n - 1) + 1) / (25 * t (n - 2))) :
  ↑(t 2020).den + (t 2020).num = 626 := by'

  suffices h_t3_div : t 3 = (106 : ℚ) / 500
  suffices h_t4_div : t 4 = ((103 : ℚ) / 50) / 525
  suffices h_t5_div : t 5 = ((5353 : ℚ) / 5250) / ((53 : ℚ) / 10)
  suffices h_t6_div : t 6 = ((206 : ℚ) / 105) / ((103 : ℚ) / 1050)
  suffices h_t7_final : t 7 = 21
  suffices h_t6_eq_t1 : t 6 = t 1
  suffices h_t7_eq_t2 : t 7 = t 2
  suffices h_period : ∀ n ≥ 1, t (n + 5) = t n
  suffices h_2020_rem : (2020 - 1) % 5 = 4
  suffices h_t2020_is_t5 : t 2020 = t 5
  suffices h_t2020_val : t 2020 = (101 : ℚ) / 525
  suffices h_coprime : Nat.Coprime 101 525
  suffices h_t2020_num : (t 2020).num = 101
  suffices h_t2020_den : (t 2020).den = 525
  suffices h_final_sum : ↑(t 2020).den + (t 2020).num = (525 : ℤ) + 101

  simpa [h_t2020_num] using h_final_sum
  try simp [h_t2020_num, h_t2020_den]
  classical
    rw [h_t2020_val]
    rfl
  on_goal 1 =>
    rw [h_t2020_val]
    norm_cast
  norm_num    <;> rfl
  norm_num [h_t2020_is_t5,h_t5_div]
  rewrite [← Nat.add_sub_of_le (by omega : 1 ≤ 2020)]
  simp [add_comm, h_period] <;> aesop
  simp
  rintro (_|n) ha
  simp at ha ⊢ <;> (try linarith)
  induction' n using Nat.twoStepInduction with n ihn
  norm_num [h_t6_eq_t1, h_t7_eq_t2, ‹_›]
  norm_num[*, add_assoc] <;> tauto
  simp_all [sq]
  norm_num only [ *, div_eq_mul_inv] at *
  norm_num [ h₀, h_t6_div]
  all_goals norm_num [h₀, h₁, h₂, h_t3_div, h_t4_div, h_t5_div, h_t6_div]
  norm_num [h₀, h₁, h_t4_div, h_t5_div, h₂] at * <;> ring
  norm_num [*, h₂] at * <;> ring
  norm_num[*, h_t3_div] at *
  norm_num[*, h₁]
