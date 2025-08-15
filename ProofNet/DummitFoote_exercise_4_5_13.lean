import Mathlib

open Fintype Subgroup Set Polynomial Ideal
open scoped BigOperators
noncomputable section

theorem DummitFoote_exercise_4_5_13 {G : Type*} [Group G] [Fintype G]
  (hG : card G = 56) :
  ∃ (p : ℕ) (P : Sylow p G), P.Normal := by

  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by norm_num
  have _ : 56 = 2 ^ 3 * 7
  exact rfl
  have _ : Fact (Nat.Prime 5)
  exact { out := h5 }
  have _ := Fact.mk h7
  have ha : 2 ^ 3 ∣ card G
  rw [hG]
  norm_num
  have hb : 7 ∣ card G
  rw [hG]
  aesop
  all_goals  norm_num at *
  have :2∣ (card G)
  exact (Nat.dvd_trans (by norm_num) ha)
  have _ : 0 < card G
  refine' Fintype.card_pos
  rw [hG] at *
  norm_num at *
  fconstructor
  tauto
  fconstructor
  first | exact Sylow.p_of_orderOf_eq_prime (by norm_cast) | constructor
  pick_goal 3
  exact ⊤
  all_goals tauto
  all_goals simp [IsPGroup]
  exact fun a ↦ ⟨5, by aesop⟩
