import Mathlib

open Filter Set TopologicalSpace
open Topology
noncomputable section

def is_topology (X : Type*) (T : Set (Set X)) :=
  univ ∈ T ∧
  (∀ s t, s ∈ T → t ∈ T → s ∩ t ∈ T) ∧
  (∀s, (∀t ∈ s, t ∈ T) → sUnion s ∈ T)

theorem Munkres_exercise_13_5b {X : Type*}
  [t : TopologicalSpace X] (A : Set (Set X)) (hA : t = generateFrom A) :
  generateFrom A = generateFrom (sInter {T | is_topology X T ∧ A ⊆ T}) := by

  apply le_antisymm (le_generateFrom ?_) (generateFrom_anti ?_) <;> simp [hA] <;> tauto
  intros t htA
  apply htA _ _ fun a ha => ?_
  constructor
  case left        => exact .univ
  constructor
  intro x y xs ys; apply GenerateOpen.inter <;> assumption
  apply GenerateOpen.sUnion
  exact GenerateOpen.basic _ ha
