import IGBlueprint.Lib.N27_4_ReturnData
import IGBlueprint.Lib.N27_4TwoSlitCutActive

/-!
# Node 27.4: the trace of the reference stage is injective (card 82)
-/

set_option autoImplicit false
noncomputable section

open IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

theorem injective_eta_of_branch {p : Pocket} {c d : Curve} {Q : Stage} (hp : p.ofChord c)
    (hd : d.Simple) (hf : p.follows d) (hpath : p.branch d = Q.path) (hQ : Q.generated)
    (hW : Continuous Q.W) (h0 : Q.W 0 = 0) (hl : Q.life = ⊤) : Function.Injective Q.η :=
  eta_injective_of_simple hQ hW h0 hl (path_simple_of_branch hp hd hf hpath)

end IGBlueprint.Lib.N27_4
