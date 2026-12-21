import IGBlueprint.Lib.N28_1Early
import IGBlueprint.Lib.N24_4Stop
import IGBlueprint.Lib.N21_3Third

/-! One almost surely finite successful stop, transported by the
stationary capacity shifts, supplies arbitrarily early successful
stops on a common conull event. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N28_1StationaryEarly

open IGBlueprint IGBlueprint.Lib.N21_3

theorem early_of_stationary_stop {p : Seed} (hp : p.good)
    (Good : PlaneRay→ℝ→Prop)
    (hscale : ∀ a d t,Good (a.viewedAt d) t→Good a (t+d))
    (Z : PlaneRay→ℝ) (hZ : RecordStop p.rayLaw PlaneRay.past Z)
    (hGood : ∀ᵐ a∂p.rayLaw,Good a (Z a)) :
    ∃ S : ℕ→PlaneRay→ℝ,(∀ n,RecordStop p.rayLaw PlaneRay.past (S n)) ∧
      ∀ᵐ a∂p.rayLaw,(∀ n,Good a (S n a)) ∧ Tendsto (fun n=>S n a) atTop atBot := by
  let P := p.rayLaw
  have hPL := rayLaw_planeLaw p hp
  letI : IsProbabilityMeasure P := hPL.1
  have hM (d : ℝ) : MeasurePreserving (fun a : PlaneRay=>a.viewedAt d) P P :=
    ⟨N24_5.measurable_viewedAt d,(hPL.2.2 d).1⟩
  let R (d : ℝ) (a : PlaneRay) := Z (a.viewedAt d)+d
  have hR (d : ℝ) : RecordStop P PlaneRay.past (R d) := N24_4.stop_view (hM d) hZ
  have hG (d : ℝ) : ∀ᵐ a∂P,Good a (R d a) := by
    have hGMap : ∀ᵐ a∂P.map (fun a : PlaneRay=>a.viewedAt d),Good a (Z a) := by rw [(hM d).map_eq];exact hGood
    filter_upwards [ae_of_ae_map (hM d).measurable.aemeasurable hGMap] with a ha
    exact hscale a d (Z (a.viewedAt d)) ha
  have hmap (d : ℝ) : P.map (fun a=>Z (a.viewedAt d))=P.map Z := by
    have hm : AEMeasurable Z (P.map (fun a : PlaneRay=>a.viewedAt d)) :=
      (hM d).map_eq.symm ▸ hZ.1
    rw [show (fun a : PlaneRay=>Z (a.viewedAt d))=Z∘(fun a=>a.viewedAt d) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hm (hM d).measurable.aemeasurable,(hM d).map_eq]
  have hdelay (d : ℝ) : P.map (fun a=>R d a-d)=P.map (R 0) := by
    have he : (fun a=>R d a-d)=(fun a=>Z (a.viewedAt d)) := by
      funext a
      simp [R]
    have he₀ : R 0=(fun a=>Z (a.viewedAt 0)) := by funext a;simp [R]
    rw [he,he₀,hmap d,hmap 0]
  exact N28_1Early.early_success_stops PlaneRay.past Good R hR hG hdelay

end IGBlueprint.Lib.N28_1StationaryEarly

#print axioms IGBlueprint.Lib.N28_1StationaryEarly.early_of_stationary_stop
