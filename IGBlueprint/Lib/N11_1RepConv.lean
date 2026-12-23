import IGBlueprint.Lib.N11_1RepConvAsm
import IGBlueprint.Lib.N11_1RepConvFrame
import IGBlueprint.Lib.N11_1RepConvFree
import IGBlueprint.Lib.N11_1RepConvFar

/-! # Node 11.1: the mean of the field off a stopped path exists -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_1Rep

/-- **The mean of the field off a stopped path exists.** -/
theorem conv : Conv := conv_of frames values free calm far

end IGBlueprint.Lib.N11_1Rep
