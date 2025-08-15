import Mathlib

open Filter Set TopologicalSpace
open Topology
noncomputable section

theorem Munkres_exercise_13_3b : ¬ ∀ X : Type, ∀s : Set (Set X),
  (∀ t : Set X, t ∈ s → (Set.Infinite tᶜ ∨ t = ∅ ∨ t = ⊤)) →
  (Set.Infinite (⋃₀ s)ᶜ ∨ (⋃₀ s) = ∅ ∨ (⋃₀ s) = ⊤) := by

  push_neg
  use Real
  use {Set.Iio 0, Set.Ioi 0}
  aesop
  exacts [Or.inl (Ici_infinite 0), Or.inl (Iic_infinite 0)]
