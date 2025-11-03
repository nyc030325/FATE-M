import Mathlib

open Polynomial

theorem problem_732 {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (a b : R[X]) (ha : degree a < n) (hb : degree b < n) (hc :Multiset.card (roots (a - b))= n) : a = b := sorry
