import Mathlib

open Fintype Set Real Ideal Polynomial
open scoped BigOperators
noncomputable section

theorem Herstein_exercise_2_5_23 {G : Type*} [Group G]
  (hG : ∀ (H : Subgroup G), H.Normal) (a b : G) :
  ∃ (j : ℤ) , b*a = a^j * b:= by

  let S := Subgroup.zpowers a
  have hS: S.Normal := (hG S)
  rcases hS.conj_mem a (Subgroup.mem_zpowers a) b with ⟨k, hk⟩
  use k
  aesop
