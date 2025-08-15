import Mathlib

open Fintype Set Real Ideal Polynomial
open scoped BigOperators
noncomputable section

theorem Herstein_exercise_2_2_3 {G : Type*} [Group G]
  {P : ℕ → Prop} {hP : P = λ i => ∀ a b : G, (a*b)^i = a^i * b^i}
  (hP1 : ∃ n : ℕ, P n ∧ P (n+1) ∧ P (n+2)) : Nonempty (CommGroup G) := by

  rcases hP1 with ⟨n, H1, H2, H3⟩
  have comm : ∀ a b : G, a * b = b * a
  simp_rw [hP] at *
  rintro a b
  have  : (a * b) ^ (n + 2) = (a * b) ^ (n + 1) * (a * b)
  rw [pow_succ]
  have : (a * b) ^ (n + 1) = a ^ (n + 1) * b ^ (n + 1) := by apply H2
  simp_all [pow_succ]
  specialize H2 a b
  specialize H3 a b
  simp only [mul_left_cancel_iff, mul_assoc] at H2 H3
  symm at H3
  nth_rw 1 [←mul_one a] at H3
  simp only [← mul_assoc, mul_one] at H3
  apply mul_right_cancel at H3
  apply mul_left_cancel (a := (b ^ n))
  rw [← mul_assoc]
  rw [← mul_assoc]
  have res : b⁻¹ * b ^ n * a * b = b⁻¹ * b ^ n * b * a
  simp only [mul_assoc, inv_mul_cancel_left]
  rw[H2]
  have : b⁻¹ * b = 1 := by group
  have : a * (b ^ n * b) = b ^ n * (b * a)
  rw [← mul_assoc, H3, ← mul_assoc]
  rw [this]
  apply mul_left_cancel (a := b⁻¹)
  simp only [← mul_assoc]
  exact res
  constructor
  exact { mul_comm := by
                   intro a b
                   exact comm a b }
