import IGBlueprint.Lib.Stm34_4
import IGBlueprint.Lib.N53_3FinAsm
import IGBlueprint.Lib.N53_3FinHei
import IGBlueprint.Lib.N53_3FinLaw
import IGBlueprint.Lib.N53_3FinBnk
import IGBlueprint.Lib.N53_3FinKnE
import IGBlueprint.Lib.N53_3FinLoE
import IGBlueprint.Lib.N53_2Fin
import IGBlueprint.Lib.N48_3Fin

/-!
# Node 53.3: the assembly with the proved steps

`corrected_of`: the corrected 53.3 from the corrected 53.1 (either form), 34.4, 36.2 (for the filling), `ArmStep` of 53.1 and the two steps
`MeasStep`, `BankStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

/-- What is used of the filling `plainFill` of the shared main. -/
theorem inp_of (h34 : IGBlueprint.Lib.Stm.n34_4) (h36 : N36_2Fin.Repaired36_2) {K : ℝ} (hK : narrow K) : Inp K (N36_2Fin.plainFill K) :=
  ⟨hK, N48_3Fin.fill_dev hK.1 h36, N48_3Fin.dev48_3_of h34 h36 K hK⟩

/-- **For one filling.** -/
theorem readings_fill (hA : ArmEnd) (hM : MeasStep) (hB : BankStep) {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} (hI : Inp K G) (hp : p.sector K)
    (hz : Labels z) (h1 : filledFix K G p z ∨ filledVer K G p z) (i : ℕ) : readingsFor K G p z (fun d => record' d) i := by
  have h2 : ∀ᵐ h ∂wpField p.r, atField K G p z h := h1.elim (fun h => h.2.2.2) fun h => h.2.2.2
  have hv : views K G p z := N53_2Fin.views_of K G p z hI.narrow hp (by
    filter_upwards [h2] with x hx i hi n using ((hx.2 n).2.2.2 i hi).1)
  obtain ⟨E, h3⟩ := env_of hI hp hz h1 hv
  obtain ⟨M, hM'⟩ := h3 i
  exact readings_of heightStep locStep hM (readStep_of_bank hB) (knownStep_of hA) lawStep E hM'

/-- **53.3, corrected**, from the inputs and the two open steps. -/
theorem corrected_of (h34 : IGBlueprint.Lib.Stm.n34_4) (h36 : N36_2Fin.Repaired36_2) (hA : ArmEnd) (hM : MeasStep) (hB : BankStep)
    (h53 : N53_1Fin.Corrected ∨ N53_1Fin.Versioned) : Corrected := by
  intro K p z hK hp hz h0 i
  exact readings_fill hA hM hB (inp_of h34 h36 hK) hp ⟨hz, h0⟩ (h53.imp (fun h => h K p z hK hp hz h0) fun h => h K p z hK hp hz h0) i

end IGBlueprint.Lib.N53_3Fin
