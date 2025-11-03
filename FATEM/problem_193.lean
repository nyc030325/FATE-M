import Mathlib

theorem problem_193 {G G' : Type*} [Group G] [Group G'] (f : G →* G') {a b : G} :
    (a * b ∈ f.ker)  ↔ (b * a ∈ f.ker) := sorry
