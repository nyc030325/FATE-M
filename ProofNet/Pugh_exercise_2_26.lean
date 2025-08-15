import Mathlib

open Filter Real Function
open scoped Topology
noncomputable section

theorem Pugh_exercise_2_26 {M : Type*} [TopologicalSpace M]
  (U : Set M) : IsOpen U ↔ ∀ x ∈ U, ¬ ClusterPt x (𝓟 Uᶜ) := by

  simp [isOpen_iff_mem_nhds, ClusterPt, inf_principal_eq_bot]
