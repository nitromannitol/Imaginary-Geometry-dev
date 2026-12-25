import MoT.S11C4A
import MoT.S11C3O

/-!
# 11.C4: the mirror form of the first cut (text Proposition 11.6, "Reflection gives its mirror version")
-/

set_option autoImplicit false
noncomputable section

open Set

namespace MoT.S11C4

open MoT.Sk11

theorem mirror_of_C3 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (H : FirstCut γ w 2) : FirstCut γ 2 w :=
  firstCut_mirror hγ hw.le (by have := hγ.1; have := hγ.2; nlinarith) H

/-- **11.C4.** `SLE_k(0; w-2)` cuts the wedge of weight `2 + w` into independent wedges of weights `2` and `w`, and their lengths match along
the chord. -/
theorem first_cut_mirror {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) : FirstCut γ 2 w :=
  mirror_of_C3 hγ hw (MoT.S11C3.first_cut_aux hγ hw)

end MoT.S11C4
