import Mathlib

--the former one is the equation x*g=h ,the latter one is the equation g*x=h
theorem problem_946 {G : Type*} [Group G] (g h : G) : ∃! x, g * x = h ∧ ∃! x, x * g = h := sorry
