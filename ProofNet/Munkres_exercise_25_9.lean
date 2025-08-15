import Mathlib

open Filter Set TopologicalSpace
open Topology
noncomputable section

theorem Munkres_exercise_25_9 {G : Type*} [TopologicalSpace G] [Group G]
  [TopologicalGroup G] (C : Set G) (h : C = connectedComponent 1) :
  IsNormalSubgroup C := by

  rw [h]
  set C' := connectedComponent (1 : G)
  constructor
  refine { one_mem := ?_, mul_mem := ?_, inv_mem := ?_ }
  apply mem_connectedComponent
  on_goal 1 => intro a b ha hb
  exact mul_mem_connectedComponent_one ha hb
  intro a ha
  apply inv_mem_connectedComponent_one
  exact ha
  intro n hn g
  change g * n * g⁻¹ ∈ connectedComponent 1
  let φ : G → G := fun a => g * a * g⁻¹
  have : Continuous φ
  apply_rules [Continuous.mul, continuous_const, continuous_id]
  have : n ∈ φ ⁻¹' (φ '' connectedComponent 1) := Set.mem_preimage.mpr (Set.mem_image_of_mem _ hn)
  replace : φ '' (connectedComponent 1) ⊆ connectedComponent (φ 1) := by
    apply Continuous.image_connectedComponent_subset; continuity
  simpa [φ] using this (mem_image_of_mem φ hn)
