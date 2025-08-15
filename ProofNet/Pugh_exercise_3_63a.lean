import Mathlib

open Filter Real Function
open scoped Topology
noncomputable section

theorem Pugh_exercise_3_63a (p : ℝ) (f : ℕ → ℝ) (hp : p > 1)
  (h : f = λ (k : ℕ) => (1 : ℝ) / (k * (log k) ^ p)) :
  ∃ l, Tendsto f atTop (𝓝 l) := by

  simp_rw [h]
  refine ⟨0, tendsto_const_nhds.div_atTop ?_⟩
  refine Tendsto.atTop_mul_atTop tendsto_natCast_atTop_atTop ?_
  exact (tendsto_rpow_atTop (by linarith)).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
