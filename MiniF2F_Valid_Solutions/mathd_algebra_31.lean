import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_31 (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n))
  (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : 9 = NNReal.sqrt (x + 9) := by

  have hu := h₀ 0
  apply tendsto_nhds_unique (h₁.comp (Filter.tendsto_add_atTop_nat 1))
  have := h₁.comp (Filter.tendsto_add_atTop_nat 1)
  have := h₀
  simp_all [Function.comp, this]
  apply NNReal.continuous_sqrt.continuousAt.tendsto.comp
  exact Filter.Tendsto.add tendsto_const_nhds h₁