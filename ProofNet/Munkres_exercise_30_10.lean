import Mathlib

open Filter Set TopologicalSpace
open Topology
noncomputable section

theorem Munkres_exercise_30_10
  {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)]
  (h : ∀ i, ∃ (s : Set (X i)), Countable s ∧ Dense s) :
  ∃ (s : Set (Π i, X i)), Countable s ∧ Dense s := by

  haveI : ∀ i, SeparableSpace (X i) := fun i => ⟨h i⟩
  apply exists_countable_dense
