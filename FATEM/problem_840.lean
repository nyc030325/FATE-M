import Mathlib

/-
49. Prove that for any integer $n \geq 3, S_{n}$ has a subgroup isomorphic with $D_{2n}$.
-/
variable (n : ℕ) (h : n ≥ 3)
theorem problem_840 : ∃ (D : Subgroup (Equiv.Perm (Fin n))), Nonempty (DihedralGroup n ≃* D) := sorry
