import Mathlib

/-
Assume that $D$ is a domain, $m$ and $n$ are coprime positive integers, $a, b \in D$. If $a^{m}=b^{m}$, $a^{n}=b^{n}$, prove that $a=b$.
-/
theorem problem_354 {R : Type*} [Ring R] [IsDomain R] (a b : R) (m n : ℕ) (hm : m > 0) (hn : n > 0) (hmn : m.Coprime n) (h₁ : a ^ m = b ^ m) (h₂ : a ^ n = b ^ n) : a = b := sorry