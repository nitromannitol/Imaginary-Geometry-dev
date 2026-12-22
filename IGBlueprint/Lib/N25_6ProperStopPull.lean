import IGBlueprint.Lib.N22_1ReindexLaw
import IGBlueprint.Lib.N25_6PlaneFiberCode
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N22_1GroundClip

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N22_1 LQGMetric

/-- The proper compact stop pulls back to the actual full absolute
entrance through the equivalent clipped ray law. Its literal marked
history agrees with the full history before the exit. -/
theorem proper_stop_pull {U V : Window} (hV : exitWindow V U)
    {P : Measure (ExitPair U)} [SigmaFinite P]
    {J : Measure (PlaneRay×PlaneField)} [SigmaFinite J]
    (hP : ∀ᵐ x∂P,x.1∈planeCont)
    (hJ : ∀ᵐ x∂J,x.1∈planeCont ∧ x.1.generated)
    (hEq : Equivalent ((J.map Prod.fst).map (fun e=>e.exitRay V)) (P.map Prod.fst))
    {τ : PlaneRay→ℝ} (hτ : exitStop V P τ) :
    RecordStop (J.map Prod.fst) PlaneRay.absolute (fun e=>τ (e.exitRay V)) ∧
      ∀ᵐ x∂J,τ (x.1.exitRay V)≤x.1.exitTime V ∧
        (τ (x.1.exitRay V),x.1.absolute (τ (x.1.exitRay V)))=
          (τ (x.1.exitRay V),(x.1.exitRay V).absolute (τ (x.1.exitRay V))) := by
  have hGeom : ∀ᵐ e∂J.map Prod.fst,e∈planeCont ∧ Tendsto e.η atBot (𝓝 0) ∧ ∃ t,e.η t∉points V :=
    ae_ray_of_pair (hJ.mono fun _ h=>h.1) (hJ.mono fun x hx=>
      ⟨hx.1,(hx.2 0).1,generated_has_exit hx.2 hV.1 (hV.2.2.1.isBounded.subset subset_closure)⟩)
  have hBound := hEq.1.ae_le (ae_ray_of_pair (A:=fun e : PlaneRay=>τ e≤e.exitTime V) hP hτ.2)
  have hStop := recordStop_comp_exit_of_hit hV.1 hGeom (recordStop_mono_ac hEq.1 hτ.1) hBound
  refine ⟨hStop,?_⟩
  have hClip : AEMeasurable (fun e : PlaneRay=>e.exitRay V) (J.map Prod.fst) :=
    aemeasurable_exitRay measurable_id (hGeom.mono fun _ h=>h.1) V
  have hBound' := ae_of_ae_map measurable_fst.aemeasurable (ae_of_ae_map hClip hBound)
  filter_upwards [hBound',hJ] with x hx hc
  have hT := (exitRay_stopped_of_hit hV.1 hc.1.1.2 (hc.2 0).1
    (generated_has_exit hc.2 hV.1 (hV.2.2.1.isBounded.subset subset_closure))).1
  change τ (x.1.exitRay V)≤(x.1.exitRay V).exitTime V at hx
  rw [hT] at hx
  refine ⟨hx,Prod.ext rfl ?_⟩
  change x.1.absolute (τ (x.1.exitRay V))=(x.1.absolute (x.1.exitTime V)).absolute (τ (x.1.exitRay V))
  rw [absolute_absolute,min_eq_right hx]

end IGBlueprint.Lib.N25_6
