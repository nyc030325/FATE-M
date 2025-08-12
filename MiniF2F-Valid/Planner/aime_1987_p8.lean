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

theorem aime_1987_p8 :
  IsGreatest { n : ℕ | 0 < n ∧ ∃! k : ℕ, (8 : ℝ) / 15 < n / (n + k) ∧ (n : ℝ) / (n + k) < 7 / 13 } 112 := by'

  suffices h_S_def (n : ℕ) : n ∈ { n : ℕ | 0 < n ∧ ∃! k : ℕ, (8 : ℝ) / 15 < n / (n + k) ∧ (n : ℝ) / (n + k) < 7 / 13 } ↔ (0 < n ∧ ∃! k : ℕ, (6 * n : ℝ) / 7 < k ∧ k < (7 * n : ℝ) / 8)
  suffices h_ineq_iff_lt_k (n k : ℕ) (hn : 0 < n) : ((n : ℝ) / (n + k) < 7 / 13) ↔ (6 * n : ℝ) / 7 < k
  suffices h_ineq_iff_k_lt (n k : ℕ) (hn : 0 < n) : ((8 : ℝ) / 15 < (n : ℝ) / (n + k)) ↔ k < (7 * n : ℝ) / 8
  suffices h_interval_width (n : ℕ) : (7 * n : ℝ) / 8 - (6 * n : ℝ) / 7 = (n : ℝ) / 56
  suffices h_existence_of_consecutive_integers (L U : ℝ) (hL : L ≥ 0) (h_width : U - L > 2) : ∃ m : ℕ, (m = Int.toNat (⌊L⌋ + 1)) ∧ (L < m) ∧ ((m : ℝ) + 1 < U)
  suffices h_interval_contains_two_integers (n : ℕ) (h_width : (n : ℝ) / 56 > 2) : ∃ k₁ k₂ : ℕ, k₁ ≠ k₂ ∧ ((6 * n : ℝ) / 7 < k₁ ∧ k₁ < (7 * n : ℝ) / 8) ∧ ((6 * n : ℝ) / 7 < k₂ ∧ k₂ < (7 * n : ℝ) / 8)
  suffices h_two_integers_contradict_uniqueness (n : ℕ) (h_exists_two : ∃ k₁ k₂ : ℕ, k₁ ≠ k₂ ∧ ((6 * n : ℝ) / 7 < k₁ ∧ k₁ < (7 * n : ℝ) / 8) ∧ ((6 * n : ℝ) / 7 < k₂ ∧ k₂ < (7 * n : ℝ) / 8)) : ¬ (∃! k : ℕ, (6 * n : ℝ) / 7 < k ∧ k < (7 * n : ℝ) / 8)
  suffices h_width_gt_2_implies_not_unique (n : ℕ) (h_width : (n : ℝ) / 56 > 2) : ¬ (∃! k : ℕ, (6 * n : ℝ) / 7 < k ∧ k < (7 * n : ℝ) / 8)
  suffices h_mem_S_imp_le_112 (n : ℕ) (h_mem_S : n ∈ { n : ℕ | 0 < n ∧ ∃! k : ℕ, (8 : ℝ) / 15 < n / (n + k) ∧ (n : ℝ) / (n + k) < 7 / 13 }) : n ≤ 112
  suffices h_gt_112_implies_width_gt_2 (n : ℕ) (hn : 112 < n) : (n : ℝ) / 56 > 2
  suffices h_width_gt_2_implies_not_unique (n : ℕ) (hn : (n : ℝ) / 56 > 2) : ¬ (∃! k : ℕ, (6 * n : ℝ) / 7 < k ∧ k < (7 * n : ℝ) / 8)
  suffices h_n_gt_112_is_not_mem_S (n : ℕ) (hn : 112 < n) : n ∉ { n : ℕ | 0 < n ∧ ∃! k : ℕ, (8 : ℝ) / 15 < n / (n + k) ∧ (n : ℝ) / (n + k) < 7 / 13 }
  suffices h_112_mem_S : 112 ∈ { n : ℕ | 0 < n ∧ ∃! k : ℕ, (8 : ℝ) / 15 < n / (n + k) ∧ (n : ℝ) / (n + k) < 7 / 13 }
  suffices h_112_pos : 0 < 112
  suffices h_112_unique_k_cond : ∃! k : ℕ, (6 * 112 : ℝ) / 7 < k ∧ k < (7 * 112 : ℝ) / 8
  suffices h_112_lower_bound : (6 * 112 : ℝ) / 7 = 96
  suffices h_112_upper_bound : (7 * 112 : ℝ) / 8 = 98
  suffices h_112_k_bounds_rewritten : (∃! k : ℕ, (6 * 112 : ℝ) / 7 < k ∧ k < (7 * 112 : ℝ) / 8) ↔ (∃! k : ℕ, (96 : ℝ) < k ∧ k < 98)
  suffices h_k_in_open_interval_iff_eq (k : ℕ) : ((96 : ℝ) < k ∧ k < 98) ↔ k = 97
  suffices h_k_gt_96_iff (k : ℕ) : (96 : ℝ) < k ↔ 97 ≤ k
  suffices h_k_lt_98_iff (k : ℕ) : k < (98 : ℝ) ↔ k ≤ 97
  suffices h_k_is_97 (k : ℕ) : 97 ≤ k ∧ k ≤ 97 ↔ k = 97
  suffices h_97_is_unique : ∃! k : ℕ, k = 97
  suffices h_112_has_unique_k_97 : ∃! k : ℕ, (96 : ℝ) < k ∧ k < 98

  refine ⟨h_112_mem_S, fun a ha ↦ h_mem_S_imp_le_112 a ha⟩
  have h_112_unique_cond_rewritten_preb := h_112_unique_k_cond <;> specialize h_112_k_bounds_rewritten <;> simp only [h_112_k_bounds_rewritten] at *
  tauto
  simp
  exact ⟨(fun hk_pair  => by linarith), fun hk  => by rw [hk]; constructor <;> linarith⟩
  norm_cast
  rw [← Nat.lt_succ_iff]
  norm_cast
  norm_cast at * <;> omega
  simp [h_112_lower_bound, h_112_upper_bound]
  norm_num
  norm_num
  norm_num
  refine ⟨97, ⟨by norm_cast, by norm_cast⟩, ?_⟩ <;> intro k h_k <;> linarith
  linarith only [h_112_mem_S]
  simp (config := {decide := false}) [h_S_def]
  norm_num1 at *
  refine ⟨97, ?_, ?_⟩ <;> norm_cast
  exact fun y ⟨kl, kr⟩ ↦ by omega
  have := h_gt_112_implies_width_gt_2 n hn  <;> simp_all
  apply h_width_gt_2_implies_not_unique n hn
  field_simp [gt_iff_lt]
  rw [lt_div_iff] <;> norm_cast <;> linarith
  specialize h_S_def n
  contrapose h_mem_S <;> simp_all
  refine' fun hn => h_width_gt_2_implies_not_unique n _
  rw  [lt_div_iff] <;> norm_cast <;>omega
  simp [h_two_integers_contradict_uniqueness _ (h_interval_contains_two_integers _ h_width)]
  obtain ⟨k₁, k₂, h_ne, hmem₁, hmem₂⟩ := h_exists_two
  simp only [ExistsUnique]
  push_neg
  exact fun x hx ↦ ⟨if x = k₁ then k₂ else k₁, by aesop⟩
  have h : (n : ℝ) > 112 := by linarith
  norm_cast at h ⊢
  simp [div_lt_iff, lt_div_iff] at h_width
  rw [mul_comm] at h_width
  simp only [Nat.cast_mul, Nat.cast_div, Nat.cast_ofNat] at h_width ⊢
  obtain ⟨k₁, h1, h6k₁, h8k₁⟩  := h_existence_of_consecutive_integers (6 * ↑n / 7) (7 * ↑n / 8) (by positivity) (by nlinarith)
  use k₁, k₁ + 1
  rw [Nat.cast_succ]
  exact ⟨ by simp [zero_lt_one],
          by constructor <;> linarith,  by linarith,  by linarith⟩
  use (⌊L⌋ + 1).toNat, by simp
  have  : ⌊L⌋ + 1 = ⌊L⌋₊ + 1
  congr!
  rw [Int.floor_eq_iff] <;> norm_cast <;> aesop
  all_goals  first | linarith | apply Nat.floor_le
  linarith                <;> contrapose h_ineq_iff_lt_k
  try linarith [Nat.lt_floor_add_one L]
  simp [this, hL, Nat.lt_floor_add_one]
  set n := ⌊L⌋₊
  have  : (n : ℝ) + 1 ≤ L + 1
  gcongr
  exact Nat.floor_le (show 0 ≤ L from hL)
  linarith [h_width]
  field_simp <;> (ring)
  field_simp [lt_div_iff, ← sub_pos]
  field_simp [@mul_add ℚ] <;> norm_cast <;> ring_nf <;> omega
  rcases k.eq_zero_or_pos with (rfl | kpos)
  simp [@div_lt_div_iff]
  field_simp  <;> norm_cast
  simp (config := { contextual := true }) [div_lt_iff, mul_comm 6 n]
  try norm_num
  have npos : (n : ℚ) > 0 := by assumption_mod_cast
  field_simp at *
  rw [div_lt_div_iff] <;> norm_cast
  rw[div_lt_iff] <;> norm_cast <;> omega
  linarith
  simp [div_lt_div_iff, mul_comm, mul_assoc, mul_left_comm]
  intro n_pos <;> field_simp [lt_div_iff, div_lt_iff]
  field_simp [← sub_pos]
  have hn : (0 : ℝ) < n := by norm_cast
  have : (0 : ℝ) < n * 15 - 8 * (n + 0) := by linarith
  ring_nf at * <;> ring
  simp [and_comm, sub_pos]
