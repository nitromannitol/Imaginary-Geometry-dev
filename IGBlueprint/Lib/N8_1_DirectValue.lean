import IGBlueprint.Lib.N8_1_DirectMean
import IGBlueprint.Lib.N8_1_RemRead
import IGBlueprint.Lib.N8_1_PassValueMeas
import IGBlueprint.Lib.N8_1_StartTravel
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N7_3

/-! 8.1/125: the direct mean is a pass value -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem DirectValue {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} (hu : u.valid) (N : ℕ)
    (hn : u.steps.length < N) {φ : Curve → ℝ} (hc : Continuous φ) {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ C, |φ C| ≤ M) :
    (∫ C, φ C ∂(directWalkLaw k s u).map Prod.snd) =
      passValue k s N (downTest8 k s u φ) (start8 (passWord k s u)) := by
  obtain ⟨-, hP, hgood, hfr, -, -⟩ := N7_3.n7_3_strict k s u hk hu
  haveI := hP
  have hpass := N8_2From73.ae_codedArc_pass hk s (prior := fun _ => ()) (upPass k s u)
    (fun _ => rfl) (fun _ => rfl) (ae_of_all _ fun _ => hu) hfr
  rw [DirectMean hk s hu hc hm hb]
  unfold passValue
  refine integral_congr_ae ?_
  filter_upwards [hgood, hpass] with h hh hp
  have harc : codedArc k s (passWord k s u) N h = (upPass k s u h).arc := hp N hn
  change downMean8 k s φ (upPass k s u h).arc (upPass k s u h).remaining
      = downMean8 k s φ (codedArc k s (passWord k s u) N h)
          (rem8 s u (codedArc k s (passWord k s u) N h))
  rw [harc, (RemRead s u).2 (upPass k s u h) rfl rfl hh.1]

end IGBlueprint.Lib.N8_1StageAlign
