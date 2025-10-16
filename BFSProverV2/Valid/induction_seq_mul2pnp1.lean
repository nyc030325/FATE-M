import Mathlib
open BigOperators Real Nat Topology

theorem induction_seq_mul2pnp1 (n : ℕ) (u : ℕ → ℕ) (h₀ : u 0 = 0)
  (h₁ : ∀ n, u (n + 1) = 2 * u n + (n + 1)) : u n = 2 ^ (n + 1) - (n + 2) := by

  induction n <;> simp [Nat.pow_succ, h₀, h₁, *] at * <;> ring
  induction' ‹ℕ› <;> simp_all <;> ring_nf <;> omega