import Mathlib


-- Example showing that a subgroup H is normal if every subgroup of G with the same cardinality as H is equal to H
theorem problem_5394 {G : Type*} [Group G] {H : Subgroup G} (hH : ∀ K : Subgroup G, (Nat.card K = Nat.card H) → (K = H)) : H.Normal := sorry