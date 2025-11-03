import Mathlib

variable {A : Type*} [CommRing A] [IsDomain A] {p : ℕ} {a : A} [Fact p.Prime]

theorem problem_713 [CharP A p] (hn : n • a = 0) (hnp : ¬ p ∣ n) : a = 0 := sorry
