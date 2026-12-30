-- CircuitCodes/AxiomCheck.lean
-- Audits the exact axiom footprint of EVERY headline theorem in the project.
-- Must report ONLY standard Lean 4 axioms (propext, Classical.choice, Quot.sound or fewer),
-- with ZERO sorryAx and ZERO Lean.ofReduceBool / Lean.trustCompiler (no native_decide).

import CircuitCodes.Defs
import CircuitCodes.Bounds
import CircuitCodes.Certificates
import CircuitCodes.Algebraic
import CircuitCodes.Cert14_17
import CircuitCodes.Cert18
import CircuitCodes.Q8LRAT
import CircuitCodes.Q8Lower

open CircuitCodes

#print axioms circuitCode_even_length
#print axioms spread3_upper_bound
#print axioms K_9_3_upper
#print axioms K_10_3_upper
#print axioms K_11_3_upper
#print axioms K_12_3_upper
#print axioms K_13_3_upper
#print axioms K_14_3_upper
#print axioms K_15_3_upper
#print axioms K_16_3_upper
#print axioms K_17_3_upper
#print axioms K_18_3_upper
#print axioms cds_Q_lower_bound
#print axioms cds_FQ_lower_bound
#print axioms gamma_c_Q8_lower
#print axioms gamma_c_Q8_lower_43
#print axioms gamma_c_Q9_lower
#print axioms gamma_c_Q10_lower
#print axioms gamma_c_FQ9_lower
#print axioms gamma_c_FQ10_lower
#print axioms checkCircuitCode_sound
#print axioms checkSpread3Mask_sound
#print axioms checkCDS_Q_sound
#print axioms checkCDS_FQ_sound
#print axioms isGray4Base_of_openBalls
#print axioms checkLRAT_sound
#print axioms q8_compact_unsat
#print axioms normalized_tight_q8_unsat
#print axioms K_10_3_witness
#print axioms K_10_3_exact
#print axioms K_11_3_witness
#print axioms K_11_3_witness_alt
#print axioms K_12_3_witness
#print axioms K_13_3_witness
#print axioms K_14_3_witness
#print axioms K_15_3_witness
#print axioms K_16_3_witness
#print axioms K_17_3_witness
#print axioms K_18_3_witness
#print axioms gray2Interleave_isCircuitCode
#print axioms spread3_doubling
#print axioms K_even_infinite_family
#print axioms K_odd_infinite_family
#print axioms gamma_c_Q10_exact
#print axioms gamma_c_Q8_upper
#print axioms gamma_c_Q9_upper
#print axioms gamma_c_FQ9_upper
#print axioms gamma_c_FQ10_upper
