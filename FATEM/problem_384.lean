import Mathlib

open Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem problem_384 (σ : Equiv.Perm α) : σ.cycleType.lcm = orderOf σ := sorry
