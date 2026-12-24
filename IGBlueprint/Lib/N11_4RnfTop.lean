import IGBlueprint.Lib.N11_4RnoEnd
import IGBlueprint.Lib.N11_4Rns
import IGBlueprint.Lib.N11_4RnhFin
import IGBlueprint.Lib.N11_4RnfFin

/-! # Node 11.4: `RimStep` and `NearOrd`, from the three parts -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Rnf

theorem rimStep : N11_4Rno.RimStep := N11_4Rno.rimStep_of N11_4Rns.standStep flowStep N11_4Rnh.shoreStep

theorem nearOrd : N11_4Rdm2.NearOrd := Wid.N11_4Rno.nearOrd_last N11_4Rns.standStep flowStep N11_4Rnh.shoreStep

end IGBlueprint.Lib.N11_4Rnf
