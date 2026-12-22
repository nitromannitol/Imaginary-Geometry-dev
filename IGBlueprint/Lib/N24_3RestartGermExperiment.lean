import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N24_3RestartGermKernel
import IGBlueprint.Lib.N24_3AnchorGermCombine
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1MarkedRecord
import IGBlueprint.Lib.N22_1AeMapSourceSigma

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint.Lib.N21_1Pair (encodeRadial measurable_encodeRadial RadialCode)
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N22_1

/-- Measurable equality of continuously coded ray outputs. -/
theorem measurableSet_continuous_ray_eq {Ω : Type} [MeasurableSpace Ω]
    {f g : Ω→ PlaneRay} (hf : Measurable f) (hg : Measurable g)
    (hfc : ∀ x,f x∈planeCont) (hgc : ∀ x,g x∈planeCont) :
    MeasurableSet {x|f x=g x} := by
  have he : {x|f x=g x}={x|encodePlane (f x)=encodePlane (g x)} := by
    ext x
    constructor
    · exact congrArg encodePlane
    · intro h
      show f x=g x
      rw [←decodePlane_encode (hfc x),←decodePlane_encode (hgc x),h]
  rw [he]
  exact measurableSet_eq_fun (measurable_encodePlane.comp hf) (measurable_encodePlane.comp hg)

/-- The coded restart reconstructs the entire anchored stopped source
ray. Its pushforward is exactly the fixed-index exit experiment. -/
theorem exists_coded_anchored_exit (p : Seed) (hp : p.good) (s : ℝ) (i : ℤ) (V : Window)
    {K : Kernel PlanePastCode Radial}
    (hPair : p.rayLaw.map (fun e=>(encodePlanePast (e.past s),e.inward s))=
      (p.rayLaw.map (fun e=>encodePlanePast (e.past s)))⊗ₘ K) :
    ∃ Y : PlanePastCode×Radial→ PlaneRay,Measurable Y ∧
      (∀ x,Y x∈planeCont) ∧
      (∀ᵐ e∂p.rayLaw,Y (encodePlanePast (e.past s),e.inward s)=(anchoredRay s i e).exitRay V) ∧
      (((p.rayLaw.map (fun e=>encodePlanePast (e.past s)))⊗ₘ K).map Y=
        p.rayLaw.map (fun e=>(anchoredRay s i e).exitRay V)) := by
  obtain ⟨d,hdm,hd⟩ := exists_plane_cut_decoder p hp s
  let D (x : PlanePastCode×Radial) := planeContinuous (d (x.1,encodeRadial x.2))
  have hDm : Measurable D := measurable_planeContinuous.comp
    (hdm.comp (measurable_fst.prodMk (measurable_encodeRadial.comp measurable_snd)))
  have hDc : ∀ x,D x∈planeCont := fun _=>planeContinuous_cont _
  let A (x : PlanePastCode×Radial) := anchoredRay s i (D x)
  have hAm : Measurable A := by
    have hj : Measurable (fun x : PlanePastCode×Radial=>i-(D x).index s) := by
      simp_rw [turnIndex_eq]
      exact measurable_const.sub (measurable_turnIndex.comp (measurable_planeEval hDm hDc measurable_const).1)
    exact measurable_liftRay hDm hDc hj
  have hAc : ∀ x,A x∈planeCont := fun x=>liftRay_cont (hDc x) _
  let Y (x : PlanePastCode×Radial) := (A x).exitRay V
  have hYm : Measurable Y := by
    convert (measurable_exitRay_version V).comp hAm using 1
    funext x
    simp [Y,planeContinuous,hAc x]
  have hYc : ∀ x,Y x∈planeCont := by
    intro x
    exact ⟨⟨(hAc x).1.1.comp (continuous_const.min continuous_id),
      (hAc x).1.2.comp (continuous_const.min continuous_id)⟩,
      (hAc x).2.comp (continuous_const.min continuous_id)⟩
  have hPL := rayLaw_planeLaw p hp
  have hc : ∀ᵐ e∂p.rayLaw,e∈planeCont := hPL.2.1.mono fun e h=>⟨continuous_of_generated h.1,h.2.1⟩
  let F (e : PlaneRay) := (encodePlanePast (e.past s),e.inward s)
  have hF : AEMeasurable F p.rayLaw :=
    (measurable_encodePlanePast.comp_aemeasurable (hPL.2.2 s).2.2.1.snd.fst).prodMk
      (hPL.2.2 s).2.2.2.1
  have hY : ∀ᵐ e∂p.rayLaw,Y (F e)=(anchoredRay s i e).exitRay V := by
    filter_upwards [hd,hc] with e he hce
    simp [Y,A,D,F,he,planeContinuous,hce]
  refine ⟨Y,hYm,hYc,hY,?_⟩
  rw [←hPair,AEMeasurable.map_map_of_aemeasurable hYm.aemeasurable hF]
  exact Measure.map_congr hY

end IGBlueprint.Lib.N24_3
