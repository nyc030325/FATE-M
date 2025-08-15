import Mathlib

open Complex Filter Function Metric Finset
open scoped BigOperators Topology

theorem Shakarchi_exercise_1_19a (z : ℂ) (hz : norm z = 1) (s : ℕ → ℂ)
    (h : s = (λ n => ∑ i ∈ (range n), i * z ^ i)) :
    ¬ ∃ y, Tendsto s atTop (𝓝 y) := by

  unhygienic with_reducible aesop
  have b : Tendsto (fun n ↦ (∑ i ∈ range <| n + 1, i * z ^ i)) atTop (𝓝 x) :=
  a.comp (tendsto_add_atTop_nat 1)
  simp_rw [sum_range_succ] at b
  have c : Tendsto (fun n : ℕ => n * z ^ n) atTop (𝓝 (x - x))
  convert (b.sub a) using 1
  simp
  simp only [sub_self, Metric.tendsto_atTop, dist_zero_right, Complex.norm_eq_abs] at c
  obtain ⟨N, hN⟩ := c 1 one_pos
  specialize hN (N+1) (by simp)
  rw [map_mul, map_pow, hz] at hN
  simp only [one_pow, mul_one, Complex.abs_natCast] at hN
  norm_num at hN
  norm_cast at hN
