import IGBlueprint.Lib.N25_3_TurnsMean
import IGBlueprint.Lib.N25_3_WindowVersion
import IGBlueprint.Lib.N25_3_Represent

/-! 25.3: containment implies the local experiment on the plane in a turns gauge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem TurnsConverse {r : ℝ} (hr : 0 < r) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → Fld ⊤}
    (hh : HasLawOn P h (Background.plane r).law) {A : Ω → Window} (ha : AEMeasurable A P)
    (hal : ∀ᵐ x ∂P, (Background.plane r).allowed (A x))
    (hc : Containment (Background.plane r) P h A) :
    LocalExperiment (Background.plane r) P h A := by
  have hb : (Background.plane r).valid := Or.inr ⟨rfl, rfl, hr⟩
  obtain ⟨D, hD, _, hAD, hcD⟩ := WindowVersion hb hh ha hal hc
  have had : ∀ᵐ x ∂P, LQGMetric.ZBAdmissible (D x) := by
    filter_upwards [hal, hAD] with x h1 h2
    rw [← h2]; exact h1.2 rfl
  obtain ⟨M, hM⟩ := TurnsMean hr hh hD had hcD
  exact Represent hh.1 hD hAD hM

end IGBlueprint.Lib.N25_3
