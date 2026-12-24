import IGBlueprint.Lib.N11_4TgcTxt
import IGBlueprint.Lib.N11_4TgcCmp
import IGBlueprint.Lib.N11_4TgbOrd

/-! # The window of the key (node 11.4) -/

set_option autoImplicit false
open Set

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2

/-- What the key of a chord fixes: the levels `6L` before the shields, at both ends. -/
def keyWin (J₀ J₁ : Junction) (x : MidChord) : Set Sph := J₀.e.near (J₀.deep x.D₀ - 6 * J₀.L) ∪ J₁.e.near (J₁.deep x.D₁ - 6 * J₁.L)

end IGBlueprint.Lib.N11_4Tgc
