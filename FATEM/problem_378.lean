import Mathlib

/-
设 $F$ 是一个域，$F_0$ 是 $F$ 的一个子域，$E, K$ 是 $F$ 的正规扩域。试证明： $E K$ 也是 $F$ 的正规扩域。
-/

variable {F F₀ : Type*} [Field F] [Field F₀] [Algebra F F₀]
variable (E K : IntermediateField F F₀) [Normal F E] [Normal F K]

theorem problem_378 [Normal F E] [Normal F K] :
  Normal F (E ⊔ K : IntermediateField F F₀) := sorry
