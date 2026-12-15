import Std
set_option autoImplicit false

namespace ATSP.Schedule

/-- If the contraction code enters its unscaled recursive branch,
    lambda^4 <= u^5 and 2^17 * u <= lambda. These guards alone imply
    lambda >= 2^85. This is a necessary condition, never a crossover. -/
theorem recursionFloor (lam u : Nat) (pos : 0 < lam)
    (scale : 2^17 * u ≤ lam) (large : lam^4 ≤ u^5) :
    2^85 ≤ lam := by
  have p : 0 < lam^4 := Nat.pow_pos pos
  apply Nat.le_of_mul_le_mul_right _ p
  calc
    2^85 * lam^4 ≤ 2^85 * u^5 := Nat.mul_le_mul_left _ large
    _ = (2^17 * u)^5 := by rw [Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ lam^5 := Nat.pow_le_pow_left scale 5
    _ = lam * lam^4 := by rw [show (5:Nat) = 4+1 from rfl,Nat.pow_succ,Nat.mul_comm]

/-- Mirrors the root guard in Engine._rec with floor division. -/
theorem rootUsesLeaf (lam : Nat) (pos : 0 < lam) (small : lam < 2^85) :
    (lam / 131072)^5 < lam^4 := by
  apply Nat.lt_of_not_ge
  intro h
  have hscale : 2^17 * (lam/131072) ≤ lam := by
    change 131072 * (lam/131072) ≤ lam
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  exact (Nat.not_le.mpr small) (recursionFloor lam _ pos hscale h)
end ATSP.Schedule
#print axioms ATSP.Schedule.recursionFloor
#print axioms ATSP.Schedule.rootUsesLeaf
