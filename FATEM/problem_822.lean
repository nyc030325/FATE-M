import Mathlib

/-Suppose that $G$ is a group and $a$ and $b$ are elements of $G$ that satisfy $a * b=b * a^{3}$. Rewrite the element $(a * b)^{2}$ in the form $b^{k} a^{r}$. (See Exercise 33 for power notation.)-/

theorem problem_822 [Group G] (a b : G) (h : a * b = b * (a ^ 3)) : ∃ k r : ℕ, (a * b) ^ 2 = b ^ k * a ^ r := sorry
