import Mathlib

open Pointwise
variable {G : Type*} [Group G] (H : Subgroup G) {g : G}

theorem problem_496 (h : ∃ g' : G, MulOpposite.op g • H = g' • H.carrier) :
  MulOpposite.op g • H = g • H.carrier ∧ g ∈ Subgroup.normalizer H := sorry
