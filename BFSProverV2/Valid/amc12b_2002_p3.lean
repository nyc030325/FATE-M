import Mathlib
open BigOperators Real Nat Topology

theorem amc12b_2002_p3 (S : Finset ℕ)
  -- note: we use (n^2 + 2 - 3 * n) over (n^2 - 3 * n + 2) because nat subtraction truncates the latter at 1 and 2
  (h₀ : ∀ n : ℕ, n ∈ S ↔ 0 < n ∧ Nat.Prime (n ^ 2 + 2 - 3 * n)) :
  S.card = 1 := by

  have : S = Finset.filter (λ n => 0 < n ∧ Nat.Prime (n ^ 2 + 2 - 3 * n)) (Finset.range 6)
  any_goals aesop (add simp [Finset.ext_iff])
  by_contra a_3
  rcases a with (_ | _ | _ | _ | b) <;> simp_all
  on_goal 1 => ring_nf at a_2
  have := Nat.Prime.eq_two_or_odd a_2
  obtain ⟨k, rfl⟩| ⟨k,rfl⟩ := Nat.even_or_odd b <;>
       ring_nf at * <;> omega