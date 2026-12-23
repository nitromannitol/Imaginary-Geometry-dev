import IGBlueprint.Lib.N50_2FinErl
import IGBlueprint.Lib.N50_2FinStem

/-!
# Node 50.2: its first clause, from `LawStep` alone

`early_free` and `used50_2_from` (N50_2FinErl) with the first part of the banks proved (`stemTyp`, N50_2FinStem). Of the steps only `LawStep` is a hypothesis.

The result is conditional: `N57_2Fin.Used50_2` is proved only when `LawStep` is.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib

/-- **The first clause of 50.2**, from `LawStep`. -/
theorem early_law (law : LawStep) (I : Inp) (h49 : Dev49_5) {K : ℝ} {u : ℂ} (hK : narrow K) (hu : u ∈ H) : earlyBanks K .bare u :=
  early_free stemTyp law I h49 hK hu

/-- **The part of 50.2 which 57.2 uses**, from `LawStep` and the inputs. -/
theorem used50_2_law (law : LawStep) (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : Open35_3) : N57_2Fin.Used50_2 :=
  used50_2_from stemTyp law h2 h3 h4 h35

end IGBlueprint.Lib.N50_2Fin
