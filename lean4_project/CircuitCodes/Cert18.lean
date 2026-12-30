-- CircuitCodes/Cert18.lean
-- Pure-kernel (rfl) certification of K(18, 3) >= 15824 via O(M * d) open-ball bitmask checking
-- on the 4-phase distance-4 base cycle Y_7912 in Q_16.
-- Zero sorry, zero native_decide, standard axioms only.

import CircuitCodes.Algebraic
import CircuitCodes.Witness18

namespace CircuitCodes

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem check_Y7912_len : witness_Y7912_Q16.length = 7912 := by rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem check_Y7912_dist : checkDistinctLt (2 ^ 16) 0 witness_Y7912_Q16 = true := by rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem check_Y7912_adj : checkStepAdj 16 witness_Y7912_Q16 = true := by rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem check_Y7912_p0 : checkOpenBallsDisjoint 16 0 (takeEvery4 witness_Y7912_Q16) = true := by rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem check_Y7912_p1 : checkOpenBallsDisjoint 16 0 (takeEvery4 (witness_Y7912_Q16.drop 1)) = true := by rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem check_Y7912_p2 : checkOpenBallsDisjoint 16 0 (takeEvery4 (witness_Y7912_Q16.drop 2)) = true := by rfl

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem check_Y7912_p3 : checkOpenBallsDisjoint 16 0 (takeEvery4 (witness_Y7912_Q16.drop 3)) = true := by rfl

/-- Headline Theorem: K(18, 3) >= 15824 (96.58% of sphere-packing ceiling 16384),
    certified purely in the Lean 4 kernel with zero sorry and zero native_decide. -/
theorem K_18_3_witness : ∃ c : List Nat, IsCircuitCode 18 3 c ∧ c.length = 15824 :=
  ⟨gray2Interleave 16 witness_Y7912_Q16,
   gray2Interleave_isCircuitCode (isGray4Base_of_openBalls
     (by rw [check_Y7912_len]; omega)
     (by rw [check_Y7912_len])
     check_Y7912_dist check_Y7912_adj
     check_Y7912_p0 check_Y7912_p1 check_Y7912_p2 check_Y7912_p3),
   by rw [gray2Interleave_length, check_Y7912_len]⟩

end CircuitCodes
