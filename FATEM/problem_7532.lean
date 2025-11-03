import Mathlib


theorem problem_7532 {G : Type*} [Group G] (H : Subgroup G) (x : H) :
  Subgroup.map H.subtype (Subgroup.centralizer {x}) = H ⊓ Subgroup.centralizer {x.1} := sorry
