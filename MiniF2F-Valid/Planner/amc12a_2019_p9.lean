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

theorem amc12a_2019_p9 (a : ℕ → ℚ) (h₀ : a 1 = 1) (h₁ : a 2 = 3 / 7)
  (h₂ : ∀ n, a (n + 2) = a n * a (n + 1) / (2 * a n - a (n + 1))) :
  ↑(a 2019).den + (a 2019).num = 8078 := by'

  suffices an_formula : ∀ n ≥ 1, a n = 3 / (4 * (n : ℚ) - 1)
  suffices a_2019_value : a 2019 = (3 : ℚ) / 8075
  suffices final_calculation : ↑(8075 : ℕ) + (3 : ℤ) = 8078

  simp_all
  <;> rfl
  try norm_cast
  <;> omega
  all_goals field_simp [an_formula] <;>(
    ring
    done
  )
  intro n base
  induction' n using Nat.twoStepInduction with step
  case _ => norm_num at * <;> norm_cast
  norm_num [h₀, mul_comm (2 : ℚ), sub_eq_zero]
  cases step <;>
  simp_all [Nat.succ_eq_add_one] <;> ring_nf
  field_simp <;>
  ring_nf <;> field_simp
    <;> ring_nf
