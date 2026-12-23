import IGBlueprint.Lib.N50_2FinTme
import IGBlueprint.Lib.N50_2FinStp
import IGBlueprint.Lib.N49_5FinPth
import IGBlueprint.Lib.N57_2FinMst

/-!
# Node 50.2: the step `MeasStep`

The lift is a random curve (57.2), and the banks are a Borel function of the lift (`exists_banks`, `pairs_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib

/-- **The step `MeasStep`.** -/
theorem measStep : MeasStep := by
  intro h35 K u hK hu hZ
  have hK0 : 0 < K := by linarith [hK.1]
  have hshape : ∀ᵐ g ∂Word.bare.field K, properShape K .bare u g (geometricBanks K .bare u g) := by
    filter_upwards [hZ] with g hg
    exact Classical.epsilon_spec (p := properShape K .bare u g) hg
  have hw := N49_5Fin.whole_ae h35 hK (N36_2Fin.bare_branching hK.1) hu
  have hX : AEMeasurable (fullLift K .bare u) (Word.bare.field K) := by
    have h1 := N57_2Fin.lift_meas (P := Word.bare.field K) (R := fun g => N33_1Rep.radialTarget K .bare u g) (N49_1Fin.measurable_RT hK0 hu)
      (hw.mono fun g h => ⟨h.1, h.2.1⟩)
    exact h1.congr (hw.mono fun g h => (N57_2Fin.trace_eq h.1 h.2.1 u h.2.2).symm)
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_banks
  refine ⟨?_, hX, hshape.mono fun g h => ⟨h, fun Z hZ => (pairs_of hZ.2.2.2.2.1).uniq (pairs_of h.2.2.2.2.1)⟩⟩
  have h1 := hΦ.comp_aemeasurable (CurveRepMeasurable.measurable_rep.comp_aemeasurable hX)
  exact h1.congr (hshape.mono fun g h => hΦ' _ _ (pairs_of h.2.2.2.2.1))

end IGBlueprint.Lib.N50_2Fin
