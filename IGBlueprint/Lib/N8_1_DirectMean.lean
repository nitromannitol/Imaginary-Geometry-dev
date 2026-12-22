import IGBlueprint.Lib.N8_1_DownActual
import IGBlueprint.Lib.N8_1_GivenIntegral
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_3GeomBase

/-! 8.1/124: the direct mean as an integral over the upward pass -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem DirectMean {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} (hu : u.valid)
    {φ : Curve → ℝ} (hc : Continuous φ) {M : ℝ} (hm : 0 ≤ M) (hb : ∀ C, |φ C| ≤ M) :
    (∫ C, φ C ∂(directWalkLaw k s u).map Prod.snd) =
      ∫ h, downMean8 k s φ (upPass k s u h).arc (upPass k s u h).remaining
        ∂(passWord k s u).field k := by
  obtain ⟨-, hP, -, hfr, -, -⟩ := N7_3.n7_3_strict k s u hk hu
  haveI := hP
  have hbm := N7_3OnePass.aemeasurable_bothPasses (s := s) hk hu
  unfold directWalkLaw
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hbm,
    integral_map (measurable_snd.comp_aemeasurable hbm) hc.aestronglyMeasurable]
  have hmeas : Measurable fun q : (Unit × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall)
      × HField => downPay8 k s φ ((arcOf q.1.2.1, q.1.2.2.2), q.2) :=
    (measurable_downPay8 hk s hc).comp
      (((measurable_arcOf.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))).prodMk
          measurable_snd)
  have e : (∫ h, φ ((Prod.snd ∘ bothPasses k s u) h) ∂(passWord k s u).field k)
      = ∫ h, downPay8 k s φ ((arcOf (upPass k s u h).endHistory, (upPass k s u h).remaining),
          (upPass k s u h).noise) ∂(passWord k s u).field k :=
    integral_congr_ae ((DownActual hk s hu φ).mono fun h hh => hh.symm)
  rw [e]
  exact GivenIntegral hfr.2
    (u := fun q => downPay8 k s φ ((arcOf q.1.2.1, q.1.2.2.2), q.2)) hmeas
    (fun q => abs_downPay8_le hb _)

end IGBlueprint.Lib.N8_1StageAlign
