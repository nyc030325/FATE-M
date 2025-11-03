import Mathlib

/-
Given a homomorphism $f : G \to H$ between two groups. Suppose the range of $f$ has $n$ elements, we need to prove that for any $g \in G$, $g^n \in \ker(f)$.
-/
variable {G H : Type*} [Group G] [Group H] (f : G →* H)

theorem problem_206 (n : ℕ) (h : Nat.card f.range = n) : ∀ g : G, (g ^ n) ∈ f.ker := sorry
