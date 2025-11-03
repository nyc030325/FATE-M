import Mathlib

/-In an integral domain $R$, if $a\in R$ and natural number $n\in\mathbb N$ satisfy $a^n=0$, then $a=0$.-/
theorem problem_252 {R : Type*} [Ring R] [IsDomain R] (a : R) (n : ℕ) (eq : a ^ n = 0) : a = 0 := sorry
