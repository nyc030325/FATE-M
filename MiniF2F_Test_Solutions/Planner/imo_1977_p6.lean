import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000000000

open BigOperators Real Nat Topology Rat

theorem imo_1977_p6
  (f : ℕ → ℕ)
  (h₀ : ∀ n, 0 < f n)
  (h₁ : ∀ n, 0 < n → f (f n) < f (n + 1)) :
  ∀ n, 0 < n → f n = n := by

  have h_one_le_fn : ∀ n : ℕ, 0 < n → 1 ≤ f n := by
    exact fun j lfj ↦by aesop

  have h_k_le_fn : ∀ k n : ℕ, 1 ≤ k → k ≤ n → k ≤ f n := by
    have step (n : ℕ) := h₀ (n + 1)
    intro k
    induction' k with ind ih
    simp[true_implies]
    intro n hind h_ind_le_n
    cases ind <;> cases n <;> aesop
    have h_le_f_n_1 := ih n_1 h_ind_le_n
    specialize h₁ n_1 (by omega)
    refine Nat.succ_le_of_lt (lt_of_le_of_lt ?_ h₁)
    first
    | linarith [ih _ (by linarith : n + 1 ≤ f n_1)]
    | specialize ih (f n_1) (by linarith)

  have h_n_le_fn : ∀ n : ℕ, 0 < n → n ≤ f n := by
    on_goal 1 => intro n h_pos
    induction' h_pos with b hb ih <;> try simp_all

  have hf_pos : ∀ n : ℕ, 0 < n → 0 < f n := by
    exact fun lx h ↦ h₀ lx

  have hf_le_ffn : ∀ n : ℕ, 0 < n → f n ≤ f (f n) := by
    intro b hb_pos
    have :=h_n_le_fn b  hb_pos
    apply  h_n_le_fn (f b)  <;> aesop

  have hf_strict_mono_on_pos : ∀ n : ℕ, 0 < n → f n < f (n + 1) := by
    intro n hu
    calc
      f n ≤ f (f n) := hf_le_ffn n hu
      _    < f (n + 1) := h₁ n hu

  have hf_strict_mono : ∀ m n : ℕ, 0 < m → m < n → f m < f n := by
    intro m n hm hmn
    induction' hmn with p hp ih
    apply hf_strict_mono_on_pos _ hm
    exact lt_trans ih (hf_strict_mono_on_pos p (hm.trans hp))

  have h_fn_lt_n_plus_1 : ∀ n : ℕ, 0 < n → f n < n + 1 := by
    contrapose! h₁
    obtain ⟨k, hk_pos, hk_le_fn⟩ := h₁
    refine' ⟨k, hk_pos, _⟩ <;> simp_all
    apply  Nat.le_of_not_lt
    apply not_lt_of_ge
    simp_all only [ge_iff_le]
    apply Nat.le_of_not_lt
    rw [not_lt, Nat.le_iff_lt_or_eq] at *
    cases' hk_le_fn with hk_le hk_eq  <;> try simp_all

  have h_final_squeeze : ∀ n : ℕ, 0 < n → n ≤ f n ∧ f n < n + 1 := by
    try exact λ n h => ⟨h_n_le_fn _ h,  h_fn_lt_n_plus_1 _ h⟩

  intro n h₀ <;>
      have h_final_squeeze := h_final_squeeze n h₀ <;>
      linarith
