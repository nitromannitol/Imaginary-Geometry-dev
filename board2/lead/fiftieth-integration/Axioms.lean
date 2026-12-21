import IGBlueprint.Lib.N21_3AngleLimits
import IGBlueprint.Lib.N21_3AngleReg
import IGBlueprint.Lib.N21_3GapInv
import IGBlueprint.Lib.N21_3GapOccupation
import IGBlueprint.Lib.N21_3InteriorDerivative
import IGBlueprint.Lib.N21_3InteriorForce
import IGBlueprint.Lib.N21_3SmallBracket
import IGBlueprint.Lib.N21_3SmallBracketLimit
import IGBlueprint.Lib.N21_3SqrtBound
import IGBlueprint.Lib.N21_3SqrtReg
import IGBlueprint.Lib.N21_3SqrtRegSize
import IGBlueprint.Lib.N4_1CommonReferenceLift
import IGBlueprint.Lib.N4_1BankCapClassify
import IGBlueprint.Lib.N4_1InnerPhysicalBankInterval

#print axioms IGBlueprint.Lib.N21_3.angleDen
#print axioms IGBlueprint.Lib.N21_3.angleNoise
#print axioms IGBlueprint.Lib.N21_3.angleGen
#print axioms IGBlueprint.Lib.N21_3.angleDen_zero
#print axioms IGBlueprint.Lib.N21_3.angleNoise_limit
#print axioms IGBlueprint.Lib.N21_3.angleGen_limit
#print axioms IGBlueprint.Lib.N21_3.angleBump
#print axioms IGBlueprint.Lib.N21_3.angleReg
#print axioms IGBlueprint.Lib.N21_3.contDiff_angleReg
#print axioms IGBlueprint.Lib.N21_3.angleReg_near
#print axioms IGBlueprint.Lib.N21_3.angleReg_eval_derivs
#print axioms IGBlueprint.Lib.N21_3.measurable_chartActive
#print axioms IGBlueprint.Lib.N21_3.ae_gap_sqrt_inv_integrable
#print axioms IGBlueprint.Lib.N21_3.gap_value_active
#print axioms IGBlueprint.Lib.N21_3.gapDrift_at_collision
#print axioms IGBlueprint.Lib.N21_3.ae_gap_zero_occupation
#print axioms IGBlueprint.Lib.N21_3.hasDerivAt_force_of_interior
#print axioms IGBlueprint.Lib.N21_3.coherent_cut_short_window
#print axioms IGBlueprint.Lib.N21_3.small_bracket_increment
#print axioms IGBlueprint.Lib.N21_3.ae_zero_of_small_bracket_limit
#print axioms IGBlueprint.Lib.N21_3.sqrt_gap_generator_lower
#print axioms IGBlueprint.Lib.N21_3.sqrtBump
#print axioms IGBlueprint.Lib.N21_3.sqrtReg
#print axioms IGBlueprint.Lib.N21_3.contDiff_sqrtReg
#print axioms IGBlueprint.Lib.N21_3.sqrtReg_near
#print axioms IGBlueprint.Lib.N21_3.sqrtReg_eval_derivs
#print axioms IGBlueprint.Lib.N21_3.sqrtReg_size
#print axioms IGBlueprint.Lib.N4_1.affine_lifts_eq
#print axioms IGBlueprint.Lib.N4_1.common_reference_lift
#print axioms IGBlueprint.Lib.N4_1.exterior_physical_bank_real
#print axioms IGBlueprint.Lib.N4_1.inner_physical_bank_interval
