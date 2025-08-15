import Mathlib

open Fintype Subgroup Set Polynomial Ideal
open scoped BigOperators
noncomputable section

theorem DummitFoote_exercise_4_5_15 {G : Type*} [Group G] [Fintype G]
  (hG : card G = 351) :
  ∃ (p : ℕ) (P : Sylow p G), P.Normal := by

  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have _ : 3 ∣ card G
  rw [hG]
  any_goals
    aesop
  norm_cast
  have this_2 : 0 < 351
  exact Nat.zero_lt_succ 350
  revert this
  refine' fun _ => _
  have _  : 351 = 13 * 27
  have : (351 : ℕ) = 13 * 27
  norm_num
  repeat' constructor
  pick_goal 7
  exact (⊤ : Subgroup G).carrier
  all_goals tauto
  simp
  simp [IsPGroup] at *
  all_goals  aesop
  exact ⟨9, by simp⟩
