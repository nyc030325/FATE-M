import Mathlib


theorem problem_1539 (G : Type*) [Group G] {H :Subgroup G} [H.Normal] (a : G) (h : 0 < orderOf a) : (orderOf <| QuotientGroup.mk (s := H) a) ∣ orderOf a := by sorry
