import Mathlib


theorem problem_4649 {G : Type*} [Group G] (f : G × G →* G) (h : ∀ x : (G × G), f x = x.1 * x.2) : CommGroup G := sorry
