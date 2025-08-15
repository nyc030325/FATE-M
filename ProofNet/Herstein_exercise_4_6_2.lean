import Mathlib

open Fintype Set Real Ideal Polynomial
open scoped BigOperators
noncomputable section

theorem Herstein_exercise_4_6_2 : Irreducible (X^3 + 3*X + 2 : Polynomial ℚ) := by

  have degeq : (X ^ 3 + 3 * X + 2 : ℚ[X]).natDegree = 3
  compute_degree!
  refine (irreducible_iff_roots_eq_zero_of_degree_le_three ?_ ?_).mpr ?_
  simp only [degeq, Nat.reduceLeDiff]
  simp only [degeq, le_refl]
  apply Multiset.eq_zero_iff_forall_not_mem.mpr
  intro r
  by_contra rin
  simp only [mem_roots', ne_eq, IsRoot.def, eval_add, eval_pow, eval_X, eval_mul, eval_ofNat, eq_self_iff_true, not_true] at rin
  have preq := rin.2
  let p := (X ^ 3 + 3 * X + 2 : ℤ[X])
  have evalr : aeval r p = 0
  simp only [aeval, eq_intCast, Int.cast_ofNat, eval₂AlgHom'_apply, eval₂_add, eval₂_mul, eval₂_ofNat, eval₂_X_pow, eval₂_X, p]
  exact preq
  have dendvd := @den_dvd_of_is_root ℤ ℚ _ _ _ _ _ _ _ _ evalr
  have numdvd := @num_dvd_of_is_root ℤ ℚ _ _ _ _ _ _ _ _ evalr
  have reqdvd := IsFractionRing.mk'_num_den' ℤ r
  have pleadcoe : p.leadingCoeff = 1
  have degp : p.natDegree = 3
  dsimp [p]
  compute_degree!
  dsimp [p]
  rw [← coeff_natDegree, degp]
  simp [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  rw [pleadcoe] at dendvd
  have pcoe0 : p.coeff 0 = 2
  simp only [add_assoc, mul_coeff_zero, coeff_add, coeff_X_zero, mul_zero, coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, add_zero, coeff_ofNat_zero, zero_add, p]
  rw [pcoe0] at numdvd
  have denle : (IsFractionRing.num ℤ r : ℤ) ≤ 2
  apply Int.le_of_dvd
  aesop
  exact numdvd
  have denge : -2 ≤ (IsFractionRing.num ℤ r : ℤ)
  apply Int.neg_dvd.mpr at numdvd
  apply Int.le_of_dvd at numdvd
  exact Int.neg_le_of_neg_le numdvd
  aesop
  have numle : (IsFractionRing.den ℤ r : ℤ) ≤ 1
  apply Int.le_of_dvd
  aesop
  exact dendvd
  have numge : -1≤ (IsFractionRing.den ℤ r : ℤ)
  apply Int.neg_dvd.mpr at dendvd
  apply Int.le_of_dvd at dendvd
  exact Int.neg_le_of_neg_le dendvd
  aesop
  have req : r = 1 ∨ r = -1 ∨ r = 2 ∨ r = -2 := by
    interval_cases IsFractionRing.num ℤ r
    all_goals
    interval_cases (IsFractionRing.den ℤ r : ℤ)
    all_goals
    simp at numge numle dendvd numdvd reqdvd
    try norm_num at numge numle dendvd numdvd
    try norm_num [← reqdvd, numdvd, dendvd, -Int.ofNat_le]
    try contradiction
  rcases req with rfl | rfl | rfl | rfl
  all_goals
    norm_num at preq
