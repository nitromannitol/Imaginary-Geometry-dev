import IGBlueprint.Lib.N22_1ExitRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N29_2Seq

theorem measurable_absolute_cont {Ω : Type} [MeasurableSpace Ω] {R : Ω→PlaneRay}
    (hR : Measurable R) (hc : ∀ x,R x∈planeCont) {s : Ω→ℝ} (hs : Measurable s) :
    Measurable (fun x=>(R x).absolute (s x)) := by
  have hV (u : ℝ) := measurable_planeEval hR hc (hs.min (measurable_const : Measurable (fun _ : Ω=>u)))
  refine measurable_planeRay_of (fun u=>(hV u).1) (fun u=>(hV u).2.1) (fun u=>(hV u).2.2) ?_ ?_
  · have he : (fun x=>decide (Continuous ((R x).absolute (s x)).U ∧ Continuous ((R x).absolute (s x)).η))=fun _=>true := by
      funext x
      exact decide_eq_true ⟨(hc x).1.1.comp (continuous_const.min continuous_id),(hc x).1.2.comp (continuous_const.min continuous_id)⟩
    rw [he]
    exact measurable_const
  · have he : (fun x=>decide (Continuous ((R x).absolute (s x)).X))=fun _=>true := by
      funext x
      exact decide_eq_true ((hc x).2.comp (continuous_const.min continuous_id))
    rw [he]
    exact measurable_const

theorem aemeasurable_absolute {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω→PlaneRay}
    (hR : Measurable R) (hc : ∀ᵐ x∂P,R x∈planeCont) {s : Ω→ℝ} (hs : AEMeasurable s P) :
    AEMeasurable (fun x=>(R x).absolute (s x)) P := by
  refine (measurable_absolute_cont (measurable_planeContinuous.comp hR)
    (fun x=>planeContinuous_cont (R x)) hs.measurable_mk).aemeasurable.congr ?_
  filter_upwards [hc,hs.ae_eq_mk] with x hx hy
  simp [planeContinuous,hx,←hy]

end IGBlueprint.Lib.N22_1
