import Mathlib
open BigOperators Real Nat Topology

theorem numbertheory_aneqprodakp4_anmsqrtanp1eq2 (a : ℕ → ℝ) (h₀ : a 0 = 1)
  (h₁ : ∀ n, a (n + 1) = (∏ k in Finset.range (n + 1), a k) + 4) :
  ∀ n ≥ 1, a n - Real.sqrt (a (n + 1)) = 2 := by

  simp [sub_eq_iff_eq_add', h₀, h₁]
  rintro (_ | n) <;> simp_all [Finset.range]
  nth_rewrite 1 [← sub_eq_iff_eq_add]
  rw [eq_comm] <;> ring
  repeat' rw [Real.sqrt_eq_iff_mul_self_eq] <;> ring
  case succ.hx =>
    nlinarith [ sq_nonneg <| a n * (Multiset.map (fun x => a x) (Multiset.range n)).prod + 2]
  apply le_of_lt
  apply _root_.add_pos' <;> try positivity
  induction n <;> simp [h₁, h₀] at * <;> nlinarith