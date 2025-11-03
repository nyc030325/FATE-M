import Mathlib

open Pointwise

variable {G : Type*} [Group G](N K : Subgroup G) [nN : N.Normal] [nK : K.Normal]
  (h1 : N ⊓ K = ⊥)

theorem problem_929  {n k : G} (nin : n ∈ N) (kin : k ∈ K) : n * k = k * n := sorry
