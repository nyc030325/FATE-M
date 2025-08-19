import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_690 :
    IsLeast { a : ℕ | 0 < a ∧ a ≡ 2 [MOD 3] ∧ a ≡ 4 [MOD 5] ∧ a ≡ 6 [MOD 7] ∧ a ≡ 8 [MOD 9] } 314 := by

  refine' ⟨ ⟨by norm_num, by decide, by decide, by decide, by decide⟩, fun x ⟨hx1, hx2, hx3, hx4⟩ => _⟩
  contrapose! hx4
  interval_cases x <;> simp_all (config := {decide := Bool.true})  [Nat.ModEq]