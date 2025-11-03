import Mathlib


-- Define an example to prove that a relation R on a set A is transitive if and only if its inverse is transitive.
theorem problem_1962 {A : Type} (R : A → A → Prop) :
  (Transitive R) ↔ (Transitive (fun x y => R y x)) := sorry
