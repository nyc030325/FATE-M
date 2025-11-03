import Mathlib

theorem problem_336 {R : Type*} [CommRing R] [IsDomain R] {p : R} (hp : p ≠ 0) : Ideal.IsPrime (Ideal.span {p}) ↔ Prime p:= sorry
