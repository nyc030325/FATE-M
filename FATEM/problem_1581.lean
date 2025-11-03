import Mathlib


theorem problem_1581 {α : Type*} [Fintype α] [DecidableEq α] (f : Equiv.Perm α ) (g : Equiv.Perm α )
(hg : Equiv.Perm.IsSwap g): Equiv.Perm.IsSwap (f * g * f⁻¹) := sorry