import Mathlib

open Filter Set TopologicalSpace
open Topology
noncomputable section

theorem Munkres_exercise_32_2a
  {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  (h : ∀ i, Nonempty (X i)) (h2 : T2Space (Π i, X i)) :
  ∀ i, T2Space (X i) := by

  inhabit ∀ i, X i
  intro i
  let _hello := Classical.decEq ι
  let f₁ : (X i) → ((i : ι) → X i) := fun x => Function.update (default : ∀ i, X i) i x
  have f₁_inj : Function.Injective f₁ := Function.update_injective _ _
  have cl_preimage_inter : ∀ s t : Set ((i : ι) → X i), (f₁ ⁻¹' (s ∩ t)) = f₁ ⁻¹' s ∩ f₁ ⁻¹' t := fun s t =>
    preimage_inter
  have cl_preimage_union : ∀ (s t : Set ((i : ι) → X i)), f₁ ⁻¹' (s ∪ t) = f₁ ⁻¹' s ∪ f₁ ⁻¹' t
  intro s t
  simp only [preimage_union]
  have cl_preimage_compl (s : Set ((i : ι) → X i)) :
    f₁ ⁻¹' (sᶜ) = (f₁ ⁻¹' s)ᶜ := preimage_compl
  refine ⟨fun x y hne => ?_⟩
  rw [← Function.Injective.ne_iff f₁_inj] at hne
  rcases t2_separation hne with ⟨u, v, hu, hv, hux, hyv, huv⟩
  refine ⟨f₁ ⁻¹' u, f₁ ⁻¹' v, ?_, ?_, ?_, ?_, ?_⟩
  exact IsOpen.preimage (continuous_const.update i continuous_id') hu
  exact hv.preimage <| continuous_const.update i continuous_id
  simpa only using hux
  simp_rw [Set.mem_preimage]
  exact hyv
  exact Disjoint.preimage _ huv
