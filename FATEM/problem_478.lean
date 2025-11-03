import Mathlib

/-
设 $R$ 是整环。试证明：环 $R$ 作PID等价于环 $R$ 作Bezout-UFD。
-/
theorem problem_478 {R : Type*} [CommRing R] [IsDomain R] :
  IsPrincipalIdealRing R ↔ UniqueFactorizationMonoid R ∧ IsBezout R := sorry
