import Mathlib

-- Suppose G and H are groups with operations ∘ and ∗ and suppose g, k ∈ G are inverses; that is, g ∘ k = e_G.
-- If φ: G → H is a group isomorphism, prove that φ(g) and φ(k) are inverses in H.
theorem problem_959 {G H : Type*} [Group G] [Group H] (φ : G →* H) (g k : G) (hgk : g = k⁻¹) : φ g = (φ k)⁻¹ := sorry
