import IGBlueprint.Lib.N11_4RnoTop
import IGBlueprint.Lib.N11_4RnoRim

/-! # Node 11.4: `NearOrd` from the three parts of the boundary of a component -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.Wid.N11_4Rno

open IGBlueprint.Lib.N11_4Rno

/-- **P1 of the middle of the redrawn chord**, from the boundary values at one time, the seen points and the limits at the other points. -/
theorem nearOrd_last (h1 : StandStep) (h2 : FlowStep) (h3 : ShoreStep) : IGBlueprint.Lib.N11_4Rdm2.NearOrd := nearOrd_of (rimStep_of h1 h2 h3)

end IGBlueprint.Lib.Wid.N11_4Rno
