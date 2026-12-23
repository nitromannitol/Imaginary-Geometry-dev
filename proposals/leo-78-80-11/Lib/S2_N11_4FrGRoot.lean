import IGBlueprint.Lib.S2_N11_4FreDefs
import IGBlueprint.Lib.N11_4FrGAsm

/-!
# Node 11.4: the gate step

`GateStep` of `N11_4FreDefs`, for any good chord, from `N11_4FrG.gate_exists`.
-/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint
namespace Lib.N11_4FrG

theorem gateStep : N11_4Fre.GateStep := by
  intro d hd ℓ hℓ hm T hT hs
  refine gate_exists hd (hℓ .right) (hℓ .left) (fun x hx hx0 hxm => ?_) hT hs
  rcases lt_or_gt_of_ne hx0 with h | h
  · have h1 := hm .left x hxm (show 0 < (-1 : ℝ) * x by linarith)
    rw [abs_of_neg h] at h1
    linarith [hx.1]
  · have h1 := hm .right x hxm (show 0 < (1 : ℝ) * x by linarith)
    rw [abs_of_pos h] at h1
    linarith [hx.2]

end Lib.N11_4FrG
end IGBlueprint
