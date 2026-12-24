import IGBlueprint.Lib.N11_4SdmAsm
import IGBlueprint.Lib.N11_4SdmCut
import IGBlueprint.Lib.N11_4SprTop
import IGBlueprint.Lib.N11_4Sfr

/-!
# Node 11.4, the middle of a side: the assembly with the proved parts filled in

`SeenNear`, `PairStep` and `FacFullR` are proved, so `MidPartA` follows from `CapWish`, `ChainPart` and `SeenPart`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Sdm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda

/-- **The part `MidPartA` of the walks, from the three parts which are still hypotheses here.** -/
theorem midPartA_of_open {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (h₁ : CapWish Adm i k p)
    (h₂ : ChainPart Adm i k p) (h₃ : SeenPart Adm i k p) : N11_4Sde.MidPartA Adm i k p :=
  midPartA_of hk h₁ h₂ h₃ seenNear N11_4Spr.pairStep N11_4Sfr.facFullR

end IGBlueprint.Lib.N11_4Sdm
