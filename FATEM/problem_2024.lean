import Mathlib

theorem problem_2024 {R R' F: Type*} [CommRing R] [CommRing R'] [IsDomain R'] (f : R →+* R') : Ideal.IsPrime (RingHom.ker f) := sorry
