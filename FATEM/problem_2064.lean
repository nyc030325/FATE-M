import Mathlib

variable {G : Type*}[Group G](α : G ≃* G)

theorem problem_2064 (h : ∀ g, g⁻¹ * α g ∈ Subgroup.center G) : ∀ a ∈ commutator G, α a = a := sorry