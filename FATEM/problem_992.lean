import Mathlib

/-$H$ is a $p$-group because the order of $f(g)$ in $H$ divides the order of $g$ in G. So every element has order a power $p^{n}$ of the same prime $p$.-/
theorem problem_992 {G H : Type*} {p : ℕ} [Group G] [Group H] [Fact p.Prime] (gp : IsPGroup p G) (f : G →* H) (sf : Function.Surjective f) : IsPGroup p H := sorry
