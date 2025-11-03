import Mathlib

--Problem :If $f$ is an odd cycle, then $f^2$ is also a cycle.
variable (n : ℕ) (f : Equiv.Perm (Fin n)) (cyc : Equiv.Perm.IsCycle f) (oddcyc : Odd (orderOf f))

theorem problem_867 : Equiv.Perm.IsCycle (f ^ 2) := sorry
