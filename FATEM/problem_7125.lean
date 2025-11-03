import Mathlib



theorem problem_7125 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : Ideal S) (HP : Ideal.IsPrime P) : Ideal.IsPrime (Ideal.comap f P) := sorry