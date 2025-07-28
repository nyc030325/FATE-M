import Mathlib
import Aesop

open BigOperators Real Nat Topology Int

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Lean Parser Elab Tactic

elab "focus' " tacs:tacticSeq1Indented : tactic => do
  match tacs.raw[0] with
  | .node _ _ args =>
    for tac in args do
      if tac[0].isMissing then continue
      focus (evalTactic tac)
  | _ => unreachable!

macro "by' " tacs:tacticSeq1Indented : term =>
  `(term| by focus' $tacs)


theorem imo_1992_p1
  (p q r : ℤ)
  (h₀ : 1 < p ∧ p < q ∧ q < r)
  (h₁ : (p - 1) * (q - 1) * (r - 1)∣(p * q * r - 1)) :
  (p, q, r) = (2, 4, 8) ∨ (p, q, r) = (3, 5, 15) := by'

  suffices h_div_reform : (p - 1) * (q - 1) * (r - 1) ∣ (p - 1) * (q - 1) + (q - 1) * (r - 1) + (r - 1) * (p - 1) + (p - 1) + (q - 1) + (r - 1)
  suffices h_p_le_3 : p ≤ 3
  suffices h_p_is_2_or_3 : p = 2 ∨ p = 3
  suffices h_case_p_eq_2 : p = 2 → (q - 1) * (r - 1) ∣ 2 * q + 2 * r - 3
  suffices h_p2_ineq : p = 2 → (q - 3) * (r - 3) ≤ 5
  suffices h_p2_q_le_6 : p = 2 → q ≤ 6
  suffices h_p2_q4 : p = 2 → q = 4
  suffices h_p2_r8 : p = 2 ∧ q = 4 → r = 8
  suffices h_case_p_eq_3 : p = 3 → 2 * (q - 1) * (r - 1) ∣ (q - 1) * (r - 1) + 3 * q + 3 * r - 4
  suffices h_p3_div_simple : p = 3 → (q - 1) * (r - 1) ∣ 3 * q + 3 * r - 4
  suffices h_p3_ineq : p = 3 → (q - 4) * (r - 4) ≤ 11
  suffices h_p3_q_le_7 : p = 3 → q ≤ 7
  suffices h_p3_q5 : p = 3 → q = 5
  suffices h_p3_r15 : p = 3 ∧ q = 5 → r = 15
  
  rcases h_p_is_2_or_3 with h_p2 | h_p3 <;> aesop
  classical
    rintro ⟨rfl, rfl⟩
    replace h₁ := h₁
    simp_all (config := {decide := true})
  interval_cases Elim : r <;> try norm_num at *
  intro h_p3_f
  revert h_p3_f
  intro h_p_is_3
  on_goal 1 => have h3_q_ge_4  : 4 ≤ q := by omega
  have h2 := h_div_reform
  have h_int := h_p3_q_le_7 h_p_is_3
  interval_cases q <;> simp_all (config := {decide := true }) [mul_assoc]
  simp [add_assoc, add_comm] at h_p3_div_simple
  obtain ⟨k, h_mul⟩ := h_div_reform
  obtain ⟨_ | _ | k, rfl⟩ | ⟨_ | _ | k, rfl⟩ := Int.even_or_odd k <;> (ring_nf at h_mul; omega)
  on_goal 1 =>
    have hr  : r < 10 := by omega
    interval_cases r <;>omega
  on_goal 1 =>
    (revert h_div_reform; ring_nf at *)
    have : r < 12 := by linarith
    interval_cases r <;> omega
  intro h_p_is_3
  any_goals nlinarith [h_p3_ineq h_p_is_3, h₀.2.1]
  intro h_p_eq_3
  have h_p3_ineq := h_p3_div_simple h_p_eq_3
  apply Int.le_of_dvd at h_p3_ineq
  nlinarith [(show 1 ≤ q by linarith)]
  nlinarith [show (0 : ℤ) < q by linarith, show (0 : ℤ) < r by linarith]
  intro h_p_eq_3_cancel
  specialize h_case_p_eq_3 h_p_eq_3_cancel
  revert h_case_p_eq_3
  intros h_new
  rw [dvd_iff_exists_eq_mul_left] at *
  obtain ⟨e, h_e⟩ := h_new
  refine' ⟨e * 2 - 1 , by nlinarith⟩
  intro h_p3
  aesop (add simp [mul_comm])
  convert h_div_reform using 1 <;>
  ring
  classical aesop
  interval_cases zaab : r <;> norm_num at *
  intro h_p_eq_2
  cases' h_p_eq_2 with h_p_eq_2
  simp at h_p_is_2_or_3 h_p2_ineq h_case_p_eq_2 h_p2_q_le_6
  classical
    have h_p2_q_ge_3 : 3 ≤ q := by omega
    interval_cases q <;> simp_all
  rw [mul_comm] at h_case_p_eq_2
  obtain ⟨z, hz⟩ := h_case_p_eq_2
  refine (lt_irrefl (6 + 2 * r - 3 : ℤ)).elim ?_
  generalize hr : r - 1 = r' at *
  have hdiv := h_div_reform
  contrapose hdiv
  classical
    revert h_div_reform
    ring_nf at *
    obtain ⟨k, hk⟩ := h₁
    omega
  obtain ⟨v, h_r_in_terms_of_m⟩ := h_case_p_eq_2
  apply lt_irrefl 5
  revert r
  intro w
  refine fun hw hw₂ hw₃ hv => False.elim (by omega)
  obtain ⟨w, hw⟩ := h_case_p_eq_2
  on_goal 1 =>
    have  : w < 3 := by nlinarith
    have  : w > -3 := by nlinarith
    interval_cases w <;> (omega)
  cases h_p_is_2_or_3 <;> intro <;> aesop
  contrapose! h_p2_ineq
  nlinarith
  intro h_case_p_eq_2_cases
  revert h_p_is_2_or_3
  cases h_case_p_eq_2_cases <;> aesop
  have bound := Int.le_of_dvd (by omega) h_case_p_eq_2
  nlinarith
  rintro rfl
  cases' h_p_is_2_or_3 with hexa hdeca
  rw [mul_comm] at h_div_reform
  revert h_div_reform
  on_goal 1 => ring_nf at *
  (
    rintro ⟨k, hind⟩;
    use k - 1;
    ring_nf at *;
    omega)
  norm_num at * <;> omega
  have hp : p ≥ 1 := by linarith
  classical
    interval_cases p <;> tauto
  have h := h₀.1
  obtain h | h := le_or_lt p 3
  first
  |linarith
  |apply le_trans
    <;> omega
  replace h_div_reform := Int.le_of_dvd (by nlinarith) h_div_reform
  aesop (add simp [mul_add, add_mul])
  simp only [mul_comm] at h_div_reform
  set div := (p - 1) * (q - 1) * (r - 1)
  contrapose! h_div_reform with h_nine_lt_div
  rw [add_assoc,add_comm]
  obtain ⟨n, h⟩ := h₁
  zify [div]
  nlinarith [mul_pos (show 0 < p - 1 from by omega) (show 0 < q - 1 from by omega), mul_pos (show 0 < p - 1 from by omega) (show 0 < r - 1 from by omega), mul_pos (show 0 < q - 1 from by omega) (show 0 < r - 1 from by omega), p, q, r]
  rcases h₁ with ⟨k, e⟩
  dsimp [Dvd.dvd]
  simp only [mul_add, add_mul, add_comm, add_left_comm] at e ⊢
  refine' ⟨k - 1, by linarith [h₀.2.1, h₀.2.2]⟩