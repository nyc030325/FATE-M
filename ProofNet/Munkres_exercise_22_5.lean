import Mathlib

open Filter Set TopologicalSpace
open Topology
noncomputable section

theorem Munkres_exercise_22_5 {X Y : Type*} [TopologicalSpace X]
  [TopologicalSpace Y] (p : X → Y) (hp : IsOpenMap p)
  (A : Set X) (hA : IsOpen A) : IsOpenMap (p ∘ Subtype.val : A → Y) := by

  intro U hU
  apply hp.comp hA.isOpenMap_subtype_val _ hU
