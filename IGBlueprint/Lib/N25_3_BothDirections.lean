import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3ForwardMain
import IGBlueprint.Lib.N25_3_ProperConverse
import IGBlueprint.Lib.N25_3_TurnsConverse
import IGBlueprint.Lib.N25_3_ConstantsConverse
import IGBlueprint.Lib.N25_3_PlaneForward

/-! 25.3: the local experiment and containment are equivalent. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem BothDirections {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Background) (h : Ω → Fld b.U) (hb : b.valid) (hh : HasLawOn P h b.law)
    (A : Ω → Window) (ha : AEMeasurable A P) (hal : ∀ᵐ x ∂P, b.allowed (A x)) :
    LocalExperiment b P h A ↔ Containment b P h A := by
  have hb' := hb
  rcases hb with ⟨hG, htop, hm, hga⟩ | ⟨hU, hm0, hg⟩
  · exact ⟨containment_of_localExperiment_proper b P h hG htop hm hga hh A ha hal,
      fun hc => ProperConverse hb' hh ha hal hc hG htop hm hga⟩
  · obtain ⟨U, m, g⟩ := b
    change U = ⊤ at hU
    change m = 0 at hm0
    subst hU
    subst hm0
    refine ⟨fun hL => PlaneForward hg hh ha hal hL, fun hc => ?_⟩
    cases g with
    | absolute => exact absurd hg id
    | constants => exact ConstantsConverse hh ha hal hc
    | turns r => exact TurnsConverse hg hh ha hal hc

end IGBlueprint.Lib.N25_3
