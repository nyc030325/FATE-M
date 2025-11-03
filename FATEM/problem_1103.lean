import Mathlib

--First we prove a lemma that any DiheralGroup element can be written as $r^i$ or $sr^i$.
theorem problem_1103 (g : DihedralGroup n) : ∃ (t : ZMod n) , g = (DihedralGroup.r t) ∨ g = (DihedralGroup.sr t) := sorry
