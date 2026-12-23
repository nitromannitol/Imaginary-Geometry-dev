import IGBlueprint.Lib.N79_1LwcMen
import IGBlueprint.Lib.N79_1LwcWin

/-!
# Node 79.1, `LawCode`: the law of the code of the field of a cut

For a finite law on the good cuts, almost every field law is a probability law, and the law of its code is measurable in the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter TopologicalSpace IGBlueprint
open scoped Topology Real

namespace IGBlueprint.Lib.N79_1Lwc

/-- **`LawCode`**, for all parameters. -/
theorem lawCode (p : PairParameters) : IGBlueprint.QMeas.LawCode p := by
  intro μ hμf hgood
  have hmk : ∀ᵐ I ∂μ, I.marked := hgood.mono fun I h => h.1
  have hloc : ∀ I : AnnularCut, I.marked → LocallyIntegrableOn (I.physicalMean p) (points I.window) := fun I hI =>
    (N79_1PosSta.harmonic_mean p hI).continuousOn.locallyIntegrableOn (I.window.isOpen.measurableSet)
  have hprob : ∀ᵐ I ∂μ, IsProbabilityMeasure (I.gaussian p) := hmk.mono fun I hI =>
    N25_2.isProbabilityMeasure_gffLaw (N79_1PosSta.greenian_window hI).2 (hloc I hI)
  refine ⟨hprob, ?_⟩
  obtain ⟨M, B, hM, hB, hMB⟩ := exists_mean_borel p μ hmk
  have hW : AEMeasurable (fun I : AnnularCut => I.window) μ := aemeasurable_window hB (hMB.mono fun I h => h.2.1)
  refine aemeasurable_law (hprob.mono fun I hI => ?_) fun c => ?_
  · exact (Measure.isProbabilityMeasure_map_iff (N79_1Field.measurable_code I.window).aemeasurable).2 hI
  · refine ⟨_, measurable_char hW.measurable_mk hM c, ?_⟩
    filter_upwards [hMB, hW.ae_eq_mk] with I hI hWI
    rw [← hWI]
    have h1 := char_code (N79_1PosSta.greenian_window hI.1).2 (hloc I hI.1) c
    refine h1.trans ?_
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show I.physicalMean p z * comb c (fit c I.window) z = M (I, z) * comb c (fit c I.window) z
    by_cases hz : z ∈ points I.window
    · rw [hI.2.2 z hz]
    · rw [comb_eq_zero c I.window hz, mul_zero, mul_zero]

end IGBlueprint.Lib.N79_1Lwc

#print axioms IGBlueprint.Lib.N79_1Lwc.lawCode
