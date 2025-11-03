import Mathlib

--先证明在有限群条件下是不可能成立的
theorem problem_969 {G : Type} [Fintype G][Group G] (H : Subgroup G)(h1 : H < ⊤) : Nonempty (G ≃* H) → False:= sorry
