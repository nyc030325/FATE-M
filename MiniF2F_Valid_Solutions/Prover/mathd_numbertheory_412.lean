import Mathlib
open BigOperators Real Nat Topology

theorem mathd_numbertheory_412 (x y : ℤ) (h₀ : x % 19 = 4) (h₁ : y % 19 = 7) :
  (x + 1) ^ 2 * (y + 5) ^ 3 % 19 = 13 := by

  open Int in
  calc
    (x + 1) ^ 2 * (y + 5) ^ 3 % 19
      = ((x % 19) + 1) ^ 2 * ((y % 19) + 5) ^ 3 % 19 := by
        simp [add_comm, add_left_comm, add_assoc, Int.add_emod, mul_comm, mul_assoc, mul_left_comm, Int.mul_emod, pow_two, pow_three]
    _ = ((4 : ℤ) + 1) ^ 2 * ((7 : ℤ) + 5) ^ 3 % 19  :=by rw [h₀, h₁]
    _ = 13                                 :=by norm_num