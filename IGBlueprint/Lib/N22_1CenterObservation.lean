import IGBlueprint.Lib.N20_0Given
import IGBlueprint.Lib.N22_1CenterVariance
import IGBlueprint.Lib.N21_3CenterReal
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N20_0RecordMeas

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3 LQGMetric

/-- The real center is exactly the evaluation of the full prescribed
mean on a fixed exterior unit test, with its absolute integer retained. -/
theorem center_mean_absolute {e : PlaneRay} {s R δ : ℝ} (p : Seed)
    (hR : 0<R) (hδ : δ<R⁻¹) (hK : e.trace s⊆closedBall (0:ℂ) R)
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (ψ : TestOn puncPlane) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0)
    (hrad : ∀ (c : Circle) (z : ℂ),ψ (c*z)=ψ z)
    {M : PlaneField} (hM : Represents M (e.outside s) (e.mean p s)) :
    M (planeTest ψ)=centerValue e p s := by
  have hB := (closedBall_subset_ball hδ).trans (recipBall_of_trace_subset hR hK hf)
  have h := apply_fixed hf p hB ψ hsupp hrad (n:=0) (by simpa using hM)
  simpa [centerValue,hψ1] using h

/-- The actual real center process stopped on a continuous absolute ray
has a continuous real version, without a circle-valued lift. -/
theorem continuous_absolute_center (p : Seed) {e : PlaneRay} (he : e∈N20_0.planeCont) :
    Continuous (centerValue e p) := by
  have hV : Continuous e.V := he.1.1.add he.2
  rw [show centerValue e p=(fun u=>p.C+cc p*e.U u+uu p*e.V u+p.b*u-π*p.σ) from
    funext (centerValue_explicit p e)]
  exact (((continuous_const.add (he.1.1.const_mul _)).add (hV.const_mul _)).add (continuous_id.const_mul _)).sub continuous_const

/-- The exterior unit-test conditional law is exactly the real center
with its deterministic variance constant minus observed capacity. -/
theorem given_absolute_center {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {R : Ω→PlaneRay} {F : Ω→PlaneField} {A : Ω→H} {t : Ω→ℝ}
    {K : Kernel H PlaneField} [IsMarkovKernel K] {M : Ω→PlaneField}
    (p : Seed) {B r δ : ℝ} (hB : 0<B) (hr : 0<r) (hrB : r≤B⁻¹)
    (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) (z : ℂ),ψ (c*z)=ψ z)
    (hGeom : ∀ᵐ x∂P,(R x).trace (t x)⊆closedBall (0:ℂ) B ∧
      IsClosed ((R x).trace (t x)) ∧ reciprocalDisk ((R x).trace (t x)) (t x) ((R x).inv (t x)))
    (hGiven : Given P A F K)
    (hG : ∀ᵐ x∂P,(K (A x)).map (fun T=>T (planeTest ψ))=
      gaussianReal (M x (planeTest ψ)) (greenCov ((R x).outside (t x)) (planeTest ψ) (planeTest ψ)).toNNReal)
    (hM : ∀ᵐ x∂P,Represents (M x) ((R x).outside (t x)) ((R x).mean p (t x))) :
    let L := K.map (fun T=>T (planeTest ψ))
    Given P A (fun x=>F x (planeTest ψ)) L ∧
      ∀ᵐ x∂P,L (A x)=gaussianReal (centerValue (R x) p (t x))
        (greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-t x).toNNReal := by
  intro L
  have hm : Measurable (fun T : PlaneField=>T (planeTest ψ)) := measurable_distOn_apply _
  have hg : Given P A (fun x=>F x (planeTest ψ)) (fun x=>(K x).map (fun T=>T (planeTest ψ))) := N29_2.given_comp_output hGiven hm
  refine ⟨N20_0.given_kernel_congr hg (ae_of_all _ fun z=>(Kernel.map_apply _ hm z).symm),?_⟩
  filter_upwards [hGeom,hG,hM] with x hx hG' hM'
  rw [show L (A x)=(K (A x)).map (fun T=>T (planeTest ψ)) from Kernel.map_apply _ hm _,hG',
    center_mean_absolute p hB (hδr.trans_le hrB) hx.1 hx.2.2 ψ hψ1 hsupp hrad hM',
    center_variance hB hr hrB hδ hδr hx.1 hx.2.1 hx.2.2 ψ hψ0 hψ1 hsupp hrad]

end IGBlueprint.Lib.N22_1
