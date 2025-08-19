import Mathlib
open BigOperators Real Nat Topology

theorem mathd_algebra_185 (s : Finset ℤ) (f : ℤ → ℤ) (h₀ : ∀ x, f x = abs (x + 4))
  (h₁ : ∀ x, x ∈ s ↔ f x < 9) : s.card = 17 := by

  have ht : s = Finset.filter (fun n : ℤ => f n < 9) (Finset.Icc (-13) 4)
  any_goals aesop (add simp [Finset.ext_iff])
  all_goals cases abs_cases (a + 4 ) <;> simp_all <;>
    omega