import IGBlueprint.Lib.N63_1FinAsm
import IGBlueprint.Lib.N63_1FinPos
import IGBlueprint.Lib.N63_1FinHst
import IGBlueprint.Lib.N63_1FinSit
import IGBlueprint.Lib.N63_1FinUms
import IGBlueprint.Lib.N63_1FinNat
import IGBlueprint.Lib.N63_1FinOld
import IGBlueprint.Lib.N63_1FinFnl
import IGBlueprint.Lib.N50_2FinBst
import IGBlueprint.Lib.N34_5FinTop
import IGBlueprint.Lib.N36_2FinEnd
import IGBlueprint.Lib.N48_1Fin
import IGBlueprint.Lib.N48_3Fin
import IGBlueprint.Lib.N48_4Fin

/-!
# Node 63.1: old and genuine shores in the unweighted comparison

Inputs: 34.2, 34.3, 34.4, 35.3. Not used: 47.2, and of 50.2 only parts of its
proof (`siteStep`, `resStep`, `pathStep`, `covStep`, `bandForm`); 62.8 enters through the contact rule behind it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (Open34_2 Open34_3 n34_5_top)
open IGBlueprint.Lib.N36_2Fin (Open35_3 Repaired36_2 n36_2_end)
open IGBlueprint.Lib.N48_1Fin (Dev48_1)
open IGBlueprint.Lib.N48_3Fin (Dev48_3)
open IGBlueprint.Lib.N50_2Fin (Inp)

/-- The inputs of the steps, from 34.2, 34.3, 34.4 and 35.3. -/
theorem inputs_of (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : Open35_3) : Inp := by
  have h36 : Repaired36_2 := n36_2_end (by intro _ _ _ _ _ P; exact h2 P) h3 h4 h35
  have h1 : Dev48_1 := N48_1Fin.dev48_1_of h4 h36
  have h3' : Dev48_3 := N48_3Fin.dev48_3_of h4 h36
  exact ⟨by intro _ _ _ _ _ P; exact h2 P, h3, h4, h35, h36, h1, h3',
    N48_4Fin.dev48_4_of h4 (n34_5_top (by intro _ _ _ _ _ P; exact h2 P) h3 h4) h1 h3'⟩

/-- The node from the inputs of the steps. -/
theorem statement_inp (I : Inp) : Statement := by
  intro Ω _ P K B hK hB
  refine ⟨posStep I.h344 P K B hK hB, ?_⟩
  refine of_cln (Φ := fun d => resolved d ∧ ∀ s, twoShores d s) hK (fun z L R hR => ?_) hB
  filter_upwards [N50_2Fin.resStep I K z L R hK hR, N50_2Fin.siteStep I K z L R hK hR, sitStep I K z L R hK hR, arcsStep I K z L R hK hR,
    natStep I K z L R hK hR, oldStep I K z L R hK hR, folStep_of N50_2Fin.bandForm I K z L R hK hR] with h a b c e f g k i j hc
  exact ⟨a i j hc, two_of hc hK (b i j hc) (a i j hc) (c i j hc) (e i j hc) (f i j hc) (g i j hc) (k i j hc)⟩

/-- **Node 63.1.** Inputs: 34.2, 34.3, 34.4, 35.3. -/
theorem n63_1_of (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : Open35_3) : Statement :=
  statement_inp (inputs_of (by intro _ _ _ _ _ P; exact h2 P) h3 h4 h35)

end IGBlueprint.Lib.N63_1Fin
