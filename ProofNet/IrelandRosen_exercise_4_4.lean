import Mathlib

open Real
open scoped BigOperators
noncomputable section

theorem IrelandRosen_exercise_4_4 {p t: ℕ} (hp0 : p.Prime) (hp1 : p = 4*t + 1)
  (a : ZMod p) :
  IsPrimitiveRoot a p ↔ IsPrimitiveRoot (-a) p := by

  haveI := Fact.mk hp0
  constructor <;> intro h
  all_goals rw [IsPrimitiveRoot.iff_def] at *; aesop
  any_goals have h := right 1; rw [Nat.dvd_one] at h; aesop
