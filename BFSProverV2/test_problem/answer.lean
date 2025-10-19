import Mathlib

open InnerProductSpace Set Topology Filter

/- 1 : easy-/
lemma EReal.add_le_iff_sub_le (a b : ℝ) (c : EReal) :
    a + b ≤ c ↔ a - c ≤ -b := by
  rw [← EReal.coe_add, ← EReal.coe_neg]
  by_cases hc : c = ⊤
  · rw [hc]
    simp only [coe_add, le_top, sub_top, coe_neg, bot_le]
  by_cases hc' : c = ⊥
  · rw [hc']
    simp only [coe_add, le_bot_iff, add_eq_bot_iff, coe_ne_bot, or_self, coe_sub_bot, coe_neg,
      top_le_iff, neg_eq_top_iff]
  lift c to ℝ using ⟨hc, hc'⟩
  rw [EReal.coe_le_coe_iff]
  symm
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
  simp only [tsub_le_iff_right, le_neg_add_iff_add_le]
  ring_nf

/- 2: easy -/
theorem Convergence_Continuous {E : Type*} [NormedAddCommGroup E] {f : E → ℝ}
    {x : E} (h : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (x' : E),
    ‖x - x'‖ ≤ δ → ‖f x' - f x‖ ≤ ε) : ContinuousAt f x := by
  rw [continuousAt_def]
  intro A amem
  rw [Metric.mem_nhds_iff] at amem
  rcases amem with ⟨ε, epos, bmem⟩
  specialize h (ε / 2) (half_pos epos)
  rcases h with ⟨δ , dpos, h⟩
  rw [Metric.mem_nhds_iff]
  use δ; constructor
  · exact dpos
  rw [Set.subset_def]
  intro x' x1mem
  have : ‖x - x'‖ ≤ δ := by
    rw [Metric.ball, Set.mem_setOf, dist_comm, dist_eq_norm_sub] at x1mem
    exact LT.lt.le x1mem
  specialize h x' this
  have H1: f x' ∈  Metric.ball (f x) ε := by
    rw [Metric.ball, Set.mem_setOf, dist_eq_norm_sub]
    apply lt_of_le_of_lt h (half_lt_self epos)
  exact bmem H1

/- 3: medium -/
lemma expansion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {f' : E → E} (hf : ∀ x : E, HasGradientAt f (f' x) x) (x p : E) :
  ∃ t : ℝ, t > 0 ∧ t < 1 ∧ f (x + p) = f x + inner (ℝ) (f' (x + t • p)) p := by
  let g := fun r : ℝ ↦ f (x + r • p)
  let g' := fun r : ℝ ↦ (inner (ℝ) (f' (x + r • p)) p : ℝ)
  have h1 : ∀ r , HasDerivAt g (g' r) r := by
    let h := fun r : ℝ ↦ x + r • p
    have : g = f ∘ h := by rfl
    rw [this]; intro r
    have : inner (ℝ) (f' (x + r • p)) p = toDual ℝ E (f' (x + r • p)) p := rfl
    simp [g']; rw [this]; apply HasFDerivAt.comp_hasDerivAt
    · apply hasGradientAt_iff_hasFDerivAt.mp
      exact hf (x + r • p)
    · apply HasDerivAt.const_add
      have ht: HasDerivAt (fun x : ℝ ↦ x) 1 r := hasDerivAt_id' r
      have : HasDerivAt (fun r : ℝ ↦ r • p) ((1 : ℝ) • p) r := by
        apply HasDerivAt.smul_const ht p
      rw [one_smul] at this; exact this
  have e1 : f (x + p) = g 1 := by simp [g]
  have e2 : f x = g 0 := by simp [g]
  have e3 : ∀ t, inner (ℝ) (f' (x + t • p)) p = g' t := by intro t; simp only [g']
  rw [e1, e2]
  have : ∃ c ∈ Set.Ioo 0 1, g' c = (g 1 - g 0) / (1 - 0) := by
    apply exists_hasDerivAt_eq_slope g g' (by norm_num)
    · have : ∀ x ∈ Icc 0 1, HasDerivAt g (g' x) x := by
        intro x _
        exact (h1 x)
      exact HasDerivAt.continuousOn this
    · simp [h1]
  rcases this with ⟨c, ⟨c1, c2⟩, h2⟩
  use c
  constructor
  · exact c1
  constructor
  · exact c2
  rw [e3 c]; simp [h2]

/- 4: hard -/
@[simp]
noncomputable instance real_smul_ereal : SMul ℝ EReal := ⟨fun a x => a * x⟩

@[mk_iff]
class ProperFunction {α : Type*} (s : Set α) (f : α → EReal) : Prop where
  -- f(x) > -∞
  uninfinity: (∀ x ∈ s, f x > ⊥)
  -- exist a x such that f(x) < +∞
  -- by_cases s is empty or nonempty
  existence_of_finite_value : (s = ∅) ∨ (∃ x ∈ s , f x < ⊤)

lemma EReal.mul_gt_bot {a b : EReal}
    (ha1 : a > ⊥) (ha2 : a < ⊤) (hb1 : b > ⊥) (hb2 : b < ⊤) :
    a * b > ⊥ := by
  lift a to ℝ using ⟨LT.lt.ne_top ha2, LT.lt.ne_bot ha1⟩
  lift b to ℝ using ⟨LT.lt.ne_top hb2, LT.lt.ne_bot hb1⟩
  exact Batteries.compareOfLessAndEq_eq_lt.mp rfl


lemma EReal.smul_add_pre (a : ℝ) {x y : EReal} (hx : x > ⊥) (hx1 : x < ⊤) (hy : y > ⊥) :
    a • (x + y) = a • x + a • y := by
  have h1 : a • (x + y) = a * (x + y) := rfl
  have h2 (z : EReal) : a • z = a * z := rfl
  rw [h1, h2 x, h2 y]
  lift x to ℝ using ⟨LT.lt.ne_top hx1, LT.lt.ne_bot hx⟩
  by_cases hy1 : y < ⊤
  · lift y to ℝ using ⟨LT.lt.ne_top hy1, LT.lt.ne_bot hy⟩
    calc _
      _ = (a * x + a * y).toEReal := EReal.coe_eq_coe_iff.mpr (left_distrib a x y)
      _ = _ := by rfl
  rw [not_lt_top_iff.mp hy1, EReal.add_top_iff_ne_bot.mpr (LT.lt.ne_bot hx)]
  have ha : a > 0 ∨ a = 0 ∨ a < 0 := trichotomous a 0
  rcases ha with ha | ha | ha
  · rw [EReal.coe_mul_top_of_pos ha]
    rw [EReal.add_top_iff_ne_bot.mpr
    (LT.lt.ne_bot <| mul_gt_bot (EReal.bot_lt_coe a) (EReal.coe_lt_top a) hx hx1)]
  · rw [ha]
    simp
  rw [EReal.coe_mul_top_of_neg ha]
  exact Eq.symm (EReal.add_bot (↑a * x))

lemma EReal.smul_add (a : ℝ) {x y : EReal} (hx : x > ⊥) (hy : y > ⊥) :
    a • (x + y) = a • x + a • y := by
  by_cases hx1 : x < ⊤
  · exact smul_add_pre a hx hx1 hy
  by_cases hy1 : y < ⊤
  · rw [add_comm]
    nth_rw 2 [add_comm]
    exact smul_add_pre a hy hy1 hx
  have xtop : x = ⊤ := not_lt_top_iff.mp hx1
  have ytop : y = ⊤ := not_lt_top_iff.mp hy1
  have htop : (⊤ : EReal) + ⊤ = ⊤ := rfl
  have amul : a • (⊤ : EReal) = a * (⊤ : EReal) := rfl
  rw [xtop, ytop, htop, amul]
  have ha : a > 0 ∨ a = 0 ∨ a < 0 := trichotomous a 0
  rcases ha with ha | ha | ha
  · rw [EReal.coe_mul_top_of_pos ha]; rfl
  · rw [ha]; simp
  rw [EReal.coe_mul_top_of_neg ha]; rfl

lemma ProperFunctionConvexOn.add {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {s : Set E} {f g : E → EReal}
    [hsf : ProperFunction s f] [hsg : ProperFunction s g]
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g) :
    ConvexOn ℝ s (f + g) := by
  exact
  ⟨hf.1, fun x hx y hy a b ha hb hab =>
  calc
    f (a • x + b • y) + g (a • x + b • y) ≤ a • f x + b • f y + (a • g x + b • g y) :=
      add_le_add (hf.2 hx hy ha hb hab) (hg.2 hx hy ha hb hab)
    _ = a • (f x + g x) + b • (f y + g y) := by
      rw [EReal.smul_add a (hsf.uninfinity x hx) (hsg.uninfinity x hx),
        EReal.smul_add b (hsf.uninfinity y hy) (hsg.uninfinity y hy), add_add_add_comm]⟩

/- 5: easy -/
theorem lowerSemicontinuousOn_iff {E : Type} [NormedAddCommGroup E] {s : Set E} {f : E → EReal} :
    LowerSemicontinuousOn f s ↔
    ∀ x ∈ s, ∀ y, f x ∈ Ioi y → ∃ u, IsOpen u ∧ x ∈ u ∧ u ∩ s ⊆ f ⁻¹' Ioi y := by
  simp [LowerSemicontinuousOn, LowerSemicontinuousWithinAt]
  exact forall₃_congr fun a _ c ↦
    imp_congr_right fun _ ↦ ⟨fun hx ↦ mem_nhdsWithin.mp hx,
    fun ⟨u, hu⟩ ↦ eventually_iff_exists_mem.mpr
    ⟨u ∩ s, mem_nhdsWithin.mpr ⟨u, hu.1, hu.2.1 , by simp⟩, fun _ hy => hu.2.2 hy⟩⟩

open Matrix Finset Filter Topology spectrum

/- 6 : medium -/
def Matrix.lowerPart {n α : Type*} [LE n] [DecidableLE n] (X : Matrix n n α) [Zero α] :
  Matrix n n α := fun i j => if j ≥ i then 0 else X i j

def Matrix.upperPart {n α : Type*} [LE n] [DecidableLE n] (X : Matrix n n α) [Zero α] :
  Matrix n n α := fun i j => if j ≤ i then 0 else X i j

abbrev Matrix.diagPart {n α : Type*} [DecidableEq n] (X : Matrix n n α) [Zero α] :=
  Matrix.diagonal (fun i => X i i)

lemma Matrix.non_zero_diag {α : Type*} {n : ℕ} [NormedField α] (A : Matrix (Fin n) (Fin n) α)
    (hA : ∀ i, A i i ≠ 0) : IsUnit (A.diagPart + A.lowerPart).det := by
  have h_diag : ∀ i, IsUnit ((A.diagPart + A.lowerPart) i i) := by
    intro i
    simp [lowerPart]
    exact hA i
  have hd : A.diagPart.BlockTriangular ⇑OrderDual.toDual := by
    simp [diagPart]
    exact blockTriangular_diagonal fun i ↦ A i i
  have hl : A.lowerPart.BlockTriangular ⇑OrderDual.toDual := by
    unfold lowerPart
    unfold BlockTriangular
    simp
    intro i j hij hji
    absurd hij
    simpa using hji.le
  have h : (A.diagPart + A.lowerPart).BlockTriangular ⇑OrderDual.toDual := by
    exact BlockTriangular.add hd hl
  have det_eq : (A.diagPart + A.lowerPart).det =
      ∏ i : (Fin n), (A.diagPart + A.lowerPart) i i :=
    det_of_lowerTriangular (A.diagPart + A.lowerPart) h
  have det_unit : IsUnit (A.diagPart + A.lowerPart).det := by
    rw [det_eq]
    simp [- add_apply]
    push_neg
    simp [- add_apply] at h_diag
    push_neg at h_diag
    rw [@prod_ne_zero_iff]
    intro a ha
    exact h_diag a
  exact det_unit
