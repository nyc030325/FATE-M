import Mathlib

open Topology Filter Real Complex TopologicalSpace Finset
open scoped BigOperators
noncomputable section

theorem Rudin_exercise_4_21a {X : Type*} [MetricSpace X]
  (K F : Set X) (hK : IsCompact K) (hF : IsClosed F) (hKF : Disjoint K F) :
  ∃ (δ : ℝ), δ > 0 ∧ ∀ (p q : X), p ∈ K → q ∈ F → dist p q ≥ δ := by

  contrapose! hKF
  contrapose! hKF
  rcases K.eq_empty_or_nonempty with (rfl | hne)
  use 1
  simp
  rcases EMetric.exists_pos_forall_lt_edist hK hF hKF with ⟨r, hr₀, hr⟩
  obtain rfl | FF := F.eq_empty_or_nonempty
  exact ⟨1, zero_lt_one, fun x y xK yE => yE.elim⟩
  simp_rw [edist_dist] at hr
  simp only [ENNReal.ofReal, lt_iInf_iff] at hr
  have hr' : 0 < r := hr₀
  refine ⟨r, hr', fun p q hp hq => ?_⟩
  specialize hr p hp q hq
  norm_cast at hr
  exact (lt_toNNReal_iff_coe_lt.1 hr).le
