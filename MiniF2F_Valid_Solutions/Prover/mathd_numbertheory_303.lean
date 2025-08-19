import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_303 (S : Finset ℕ)
  (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : (∑ k in S, k) = 111 := by

  suffices H : S = Finset.filter (λ n => 2 ≤ n ∧
      (171 % n) = (80 % n) ∧ (468 % n) = (13 % n)) (Finset.range 469) by
    rw [H]
    native_decide
  ext n <;> simp [ModEq, ← ZMod.intCast_eq_intCast_iff] at * <;> aesop
  by_contra m
  rewrite [Nat.mod_eq_of_lt, Nat.mod_eq_of_lt] at * <;>omega