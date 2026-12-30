-- CircuitCodes/Cert14_17.lean
-- Pure-kernel (rfl) certifications of spread-3 circuit code lower-bound witnesses for d = 14..17:
--   - K(14, 3) >= 960
--   - K(15, 3) >= 2048
--   - K(16, 3) >= 4008
--   - K(17, 3) >= 8160
-- Zero sorry, zero native_decide, standard axioms only.

import CircuitCodes.Algebraic
import CircuitCodes.Witness14
import CircuitCodes.Witness15
import CircuitCodes.Witness16
import CircuitCodes.Witness17

namespace CircuitCodes

/-! ### Dimension 14: K(14, 3) >= 960 -/

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem check_Y480_len : witness_Y480_Q12.length = 480 := by rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem check_Y480_dist : checkDistinctLt (2 ^ 12) 0 witness_Y480_Q12 = true := by rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem check_Y480_adj : checkStepAdj 12 witness_Y480_Q12 = true := by rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem check_Y480_p0 : checkOpenBallsDisjoint 12 0 (takeEvery4 witness_Y480_Q12) = true := by rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem check_Y480_p1 : checkOpenBallsDisjoint 12 0 (takeEvery4 (witness_Y480_Q12.drop 1)) = true := by rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem check_Y480_p2 : checkOpenBallsDisjoint 12 0 (takeEvery4 (witness_Y480_Q12.drop 2)) = true := by rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem check_Y480_p3 : checkOpenBallsDisjoint 12 0 (takeEvery4 (witness_Y480_Q12.drop 3)) = true := by rfl

theorem K_14_3_witness : ∃ c : List Nat, IsCircuitCode 14 3 c ∧ c.length = 960 :=
  ⟨gray2Interleave 12 witness_Y480_Q12,
   gray2Interleave_isCircuitCode (isGray4Base_of_openBalls
     (by rw [check_Y480_len]; omega)
     (by rw [check_Y480_len])
     check_Y480_dist check_Y480_adj
     check_Y480_p0 check_Y480_p1 check_Y480_p2 check_Y480_p3),
   by rw [gray2Interleave_length, check_Y480_len]⟩

/-! ### Dimension 15: K(15, 3) >= 2048 -/

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem check_Y1024_len : witness_Y1024_Q13.length = 1024 := by rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem check_Y1024_dist : checkDistinctLt (2 ^ 13) 0 witness_Y1024_Q13 = true := by rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem check_Y1024_adj : checkStepAdj 13 witness_Y1024_Q13 = true := by rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem check_Y1024_p0 : checkOpenBallsDisjoint 13 0 (takeEvery4 witness_Y1024_Q13) = true := by rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem check_Y1024_p1 : checkOpenBallsDisjoint 13 0 (takeEvery4 (witness_Y1024_Q13.drop 1)) = true := by rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem check_Y1024_p2 : checkOpenBallsDisjoint 13 0 (takeEvery4 (witness_Y1024_Q13.drop 2)) = true := by rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem check_Y1024_p3 : checkOpenBallsDisjoint 13 0 (takeEvery4 (witness_Y1024_Q13.drop 3)) = true := by rfl

theorem K_15_3_witness : ∃ c : List Nat, IsCircuitCode 15 3 c ∧ c.length = 2048 :=
  ⟨gray2Interleave 13 witness_Y1024_Q13,
   gray2Interleave_isCircuitCode (isGray4Base_of_openBalls
     (by rw [check_Y1024_len]; omega)
     (by rw [check_Y1024_len])
     check_Y1024_dist check_Y1024_adj
     check_Y1024_p0 check_Y1024_p1 check_Y1024_p2 check_Y1024_p3),
   by rw [gray2Interleave_length, check_Y1024_len]⟩

/-! ### Dimension 16: K(16, 3) >= 4008 -/

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
theorem check_Y2004_len : witness_Y2004_Q14.length = 2004 := by rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem check_Y2004_dist : checkDistinctLt (2 ^ 14) 0 witness_Y2004_Q14 = true := by rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem check_Y2004_adj : checkStepAdj 14 witness_Y2004_Q14 = true := by rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem check_Y2004_p0 : checkOpenBallsDisjoint 14 0 (takeEvery4 witness_Y2004_Q14) = true := by rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem check_Y2004_p1 : checkOpenBallsDisjoint 14 0 (takeEvery4 (witness_Y2004_Q14.drop 1)) = true := by rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem check_Y2004_p2 : checkOpenBallsDisjoint 14 0 (takeEvery4 (witness_Y2004_Q14.drop 2)) = true := by rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem check_Y2004_p3 : checkOpenBallsDisjoint 14 0 (takeEvery4 (witness_Y2004_Q14.drop 3)) = true := by rfl

theorem K_16_3_witness : ∃ c : List Nat, IsCircuitCode 16 3 c ∧ c.length = 4008 :=
  ⟨gray2Interleave 14 witness_Y2004_Q14,
   gray2Interleave_isCircuitCode (isGray4Base_of_openBalls
     (by rw [check_Y2004_len]; omega)
     (by rw [check_Y2004_len])
     check_Y2004_dist check_Y2004_adj
     check_Y2004_p0 check_Y2004_p1 check_Y2004_p2 check_Y2004_p3),
   by rw [gray2Interleave_length, check_Y2004_len]⟩

/-! ### Dimension 17: K(17, 3) >= 8160 -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem check_Y4080_len : witness_Y4080_Q15.length = 4080 := by rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem check_Y4080_dist : checkDistinctLt (2 ^ 15) 0 witness_Y4080_Q15 = true := by rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem check_Y4080_adj : checkStepAdj 15 witness_Y4080_Q15 = true := by rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem check_Y4080_p0 : checkOpenBallsDisjoint 15 0 (takeEvery4 witness_Y4080_Q15) = true := by rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem check_Y4080_p1 : checkOpenBallsDisjoint 15 0 (takeEvery4 (witness_Y4080_Q15.drop 1)) = true := by rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem check_Y4080_p2 : checkOpenBallsDisjoint 15 0 (takeEvery4 (witness_Y4080_Q15.drop 2)) = true := by rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem check_Y4080_p3 : checkOpenBallsDisjoint 15 0 (takeEvery4 (witness_Y4080_Q15.drop 3)) = true := by rfl

theorem K_17_3_witness : ∃ c : List Nat, IsCircuitCode 17 3 c ∧ c.length = 8160 :=
  ⟨gray2Interleave 15 witness_Y4080_Q15,
   gray2Interleave_isCircuitCode (isGray4Base_of_openBalls
     (by rw [check_Y4080_len]; omega)
     (by rw [check_Y4080_len])
     check_Y4080_dist check_Y4080_adj
     check_Y4080_p0 check_Y4080_p1 check_Y4080_p2 check_Y4080_p3),
   by rw [gray2Interleave_length, check_Y4080_len]⟩

end CircuitCodes
