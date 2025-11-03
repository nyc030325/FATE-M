import Mathlib

/-
Assume $R$ is commutative. Prove that if $P$ is a prime ideal of $R$ and $P$ contains no zero divisors then $R$ is an integral domain.
-/
theorem problem_437 {R : Type*} [CommRing R] {P : Ideal R} [Nontrivial P] (h : P.IsPrime) (hz : NoZeroDivisors P) : IsDomain R := sorry
