import IGBlueprint.Lib.N24_3CircleLiftRead
import IGBlueprint.Lib.N24_3ClockPrefixRead
import IGBlueprint.Lib.N21_2PlaneCode

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open TopologicalSpace (NonemptyCompacts)
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N21_3 N20_0 N21_2
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- At a supplied source time, take the absolute boundary argument
at the driver and force mark of the actual source hull. -/
def markedImageRead (W : ℂ≃ₜℂ)
    (A : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ→ℝ)
    (x : PlaneRay×ℝ) : ℝ×ℝ :=
  let K := jointHullRead x
  let K' := K.map W W.continuous
  let e := planeContinuous x.1
  let U := e.U x.2
  let X := e.X x.2
  let ell (v : ℝ) := v + A ((K,K'),cis v)
  imageMark ell U X

theorem measurable_markedImageRead (W : ℂ≃ₜℂ)
    {A : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ→ℝ} (hA : Measurable A) :
    Measurable (markedImageRead W A) := by
  have hK := measurable_jointHullRead
  have hK' := (W.continuous.nonemptyCompacts_map).measurable.comp hK
  obtain ⟨hU,hX,_⟩ := measurable_planeEval (measurable_planeContinuous.comp measurable_fst)
    (fun x : PlaneRay×ℝ=>planeContinuous_cont x.1) measurable_snd
  have hcis : Continuous cis := by unfold cis;fun_prop
  have hL {v : PlaneRay×ℝ→ℝ} (hv : Measurable v) :
      Measurable (fun x=>v x+A ((jointHullRead x,(jointHullRead x).map W W.continuous),cis (v x))) :=
    hv.add (hA.comp ((hK.prodMk hK').prodMk (hcis.measurable.comp hv)))
  exact (hL hU.neg).neg.prodMk ((hL hU.neg).sub (hL (hU.neg.sub hX)))

def cutSourceTime (θ : PlaneRay×ℝ→ℝ) (x : PlaneRay×ℝ) (t : ℝ) : ℝ :=
  min x.2 (inverseClockRead (cutImageClock θ) (x,t))

theorem measurable_cutSourceTime {θ : PlaneRay×ℝ→ℝ} (hθ : Measurable θ) (t : ℝ) :
    Measurable (fun x=>cutSourceTime θ x t) :=
  measurable_snd.min ((measurable_inverseClockRead (measurable_cutImageClock hθ)).comp
    (measurable_id.prodMk measurable_const))

/-- Transport with any prescribed finite source cut. The pointwise
calculation is encoded by the standard continuous plane path decoder.
On actual continuous transports it is exactly the raw marked image. -/
def rawMarkedTransport (W : ℂ≃ₜℂ) (θ : PlaneRay×ℝ→ℝ)
    (A : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ→ℝ) (x : PlaneRay×ℝ) : PlaneRay :=
  ⟨fun t=>(markedImageRead W A (x.1,cutSourceTime θ x t)).1,
   fun t=>(markedImageRead W A (x.1,cutSourceTime θ x t)).2,
   fun t=>W ((planeContinuous x.1).η (cutSourceTime θ x t))⟩

def markedTransport (W : ℂ≃ₜℂ) (θ : PlaneRay×ℝ→ℝ)
    (A : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ→ℝ) (x : PlaneRay×ℝ) : PlaneRay :=
  decodePlane (encodePlane (rawMarkedTransport W θ A x))

theorem measurable_markedTransport (W : ℂ≃ₜℂ) {θ : PlaneRay×ℝ→ℝ} (hθ : Measurable θ)
    {A : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ→ℝ} (hA : Measurable A) :
    Measurable (markedTransport W θ A) := by
  apply measurable_decodePlane.comp
  have hp (t : ℝ) := measurable_fst.prodMk (measurable_cutSourceTime hθ t)
  have hm (t : ℝ) := (measurable_markedImageRead W hA).comp (hp t)
  have hη (t : ℝ) := W.continuous.measurable.comp ((measurable_planeEval
    (measurable_planeContinuous.comp measurable_fst)
    (fun x : PlaneRay×ℝ=>planeContinuous_cont x.1) (measurable_cutSourceTime hθ t)).2.2)
  exact (measurable_encodeRealPath.comp (Measurable.of_eval fun t=>(hm t).fst)).prodMk
    ((measurable_encodeRealPath.comp (Measurable.of_eval fun t=>(hm t).snd)).prodMk
      ((measurable_encodeRealPath.comp (Measurable.of_eval fun t=>Complex.continuous_re.measurable.comp (hη t))).prodMk
        (measurable_encodeRealPath.comp (Measurable.of_eval fun t=>Complex.continuous_im.measurable.comp (hη t)))))

theorem markedTransport_eq {W : ℂ≃ₜℂ} {θ : PlaneRay×ℝ→ℝ}
    {A : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ→ℝ} {x : PlaneRay×ℝ}
    (hc : rawMarkedTransport W θ A x∈planeCont) :
    markedTransport W θ A x=rawMarkedTransport W θ A x := decodePlane_encode hc

end IGBlueprint.Lib.N24_3
