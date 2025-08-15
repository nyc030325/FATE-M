import Mathlib

open Fintype Set Real Ideal Polynomial
open scoped BigOperators
noncomputable section

theorem Herstein_exercise_2_5_43 (G : Type*) [Group G] [Fintype G]
  (hG : card G = 9) :
  Nonempty (CommGroup G) := by

  have : 9 = 3 ^ 2 := rfl
  rw [this] at hG
  let _I :∀ {n}, CommGroup (Multiplicative (ZMod n)) := by infer_instance
  have hprime : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let _ : Fact (Nat.Prime 3) := hprime
  have key  : Fintype.card G = Fintype.card (Multiplicative (ZMod 9))
  simpa only [hG, this] using (card_multiplicative (ZMod 9) : _).symm
  have aux := card_eq.1 key
  have : CommGroup (Multiplicative (ZMod 9)) := inferInstance
  haveI := aux.some.commGroup
  exact Nonempty.intro this
