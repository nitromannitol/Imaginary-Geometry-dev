import IGBlueprint.Lib.N25_3_MaskedGerm
import IGBlueprint.Lib.N25_3_WindowVersion
import IGBlueprint.Lib.N25_3_RestoreProper
import IGBlueprint.Lib.N25_3_Represent

/-! 25.3: containment implies the local experiment on a proper domain. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem ProperConverse {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Background} (hb : b.valid) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law) {A : Ω → Window}
    (ha : AEMeasurable A P) (hal : ∀ᵐ x ∂P, b.allowed (A x)) (hc : Containment b P h A)
    (hg : Greenian b.U) (ht : b.U ≠ ⊤)
    (hm : Harmonic (points b.U) b.m) (ha₀ : b.gauge = .absolute) :
    LocalExperiment b P h A := by
  obtain ⟨D, hD, hDle, hAD, hcD⟩ := WindowVersion hb hh ha hal hc
  have had : ∀ᵐ x ∂P, LQGMetric.ZBAdmissible (if D x = b.U then (⊥ : Window) else D x) := by
    refine Eventually.of_forall fun x => InteractingSLE.GFF.zbAdmissible_mono ?_ hg.2
    split_ifs
    exacts [bot_le, hDle x]
  obtain ⟨M, hM⟩ := MaskedGerm hb hh hD hDle hcD (fun h => absurd h ht) had
  exact Represent hh.1 hD hAD (RestoreProper hb hh hD hDle hcD hg ht hm ha₀ hM)

end IGBlueprint.Lib.N25_3
