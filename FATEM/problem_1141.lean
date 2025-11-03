import Mathlib

variable {p : ℕ} [Fact p.Prime]
theorem problem_1141 : Nat.card (AddAut (ZMod p)) = p - 1 := sorry
