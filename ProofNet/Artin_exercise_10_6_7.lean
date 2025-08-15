import Mathlib

open Function Fintype Subgroup Ideal Polynomial Submodule Zsqrtd
open scoped BigOperators
noncomputable section

theorem Artin_exercise_10_6_7 {I : Ideal GaussianInt}
  (hI : I ≠ ⊥) : ∃ (z : I), z ≠ 0 ∧ (z : GaussianInt).im = 0 := by

  rcases I.ne_bot_iff.mp hI with ⟨z1, hz1⟩
  cases' hz1 with hz1_I hz1_ne
  let z1_norm := norm z1
  have hz1_norm_ne : z1_norm ≠ 0
  simp [z1_norm, hz1_ne]
  have bot_mem : (⟨z1_norm, 0⟩ : GaussianInt) ∈ I
  convert I.mul_mem_left (⟨z1.re, - z1.im⟩ : GaussianInt) hz1_I
  simp [z1_norm]
  repeat
    simp [Zsqrtd.norm]
    ring
  use ⟨z1_norm, 0⟩
  simp [hz1_norm_ne, bot_mem]
  suffices (⟨z1_norm, 0⟩ : GaussianInt).norm ≠ 0 by
    intro h0
    rw [h0] at this
    simp at this
  rw [Zsqrtd.norm_def]
  aesop
