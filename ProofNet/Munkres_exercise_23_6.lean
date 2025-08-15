import Mathlib

open Filter Set TopologicalSpace
open Topology
noncomputable section

theorem Munkres_exercise_23_6 {X : Type*}
  [TopologicalSpace X] {A C : Set X} (hc : IsConnected C)
  (hCA : C ∩ A ≠ ∅) (hCXA : C ∩ Aᶜ ≠ ∅) :
  C ∩ (frontier A) ≠ ∅ := by

  contrapose! hCXA
  by_contra hc'
  have := hc.isPreconnected
  refine' hc' _
  revert this
  rcases eq_empty_or_nonempty (C ∩ A) with h | h
  simp [h] at hCA
  intro h'
  rw [isPreconnected_closed_iff] at h'
  contrapose! h'
  refine ⟨closure A, closure Aᶜ, isClosed_closure, isClosed_closure, ?_, ?_, ?_, ?_⟩
  rw [← closure_union, union_compl_self, closure_univ]
  exact subset_univ _
  exact h.mono (inter_subset_inter_right C subset_closure)
  refine h'.imp fun x hx => ?_
  exact ⟨hx.1, subset_closure hx.2⟩
  rw [← frontier_eq_closure_inter_closure, inter_comm C]
  rwa [inter_comm]
