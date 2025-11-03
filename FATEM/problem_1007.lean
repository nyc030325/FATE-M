import Mathlib

open Pointwise

variable {G : Type*} [Group G] (H : Subgroup G)

theorem problem_1007 (a b : G) : (a • (H : Set G)) ∩ (b • (H : Set G)) ≠ ∅ →
  QuotientGroup.mk (s := H) a = QuotientGroup.mk (s := H) b  := by sorry
