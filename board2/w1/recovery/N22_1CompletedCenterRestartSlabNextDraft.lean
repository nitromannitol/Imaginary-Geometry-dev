import IGBlueprint.Lib.N22_1CompletedCenterRead
import IGBlueprint.Lib.N22_1AbsoluteSlabExpCompletion
import IGBlueprint.Lib.N22_1StoppedAnglesRead
import IGBlueprint.Lib.N22_1SlabJointProduct
import IGBlueprint.Lib.N22_1WienerPathJoint
import InteractingSLE.Spec.ZhanGT4.A1RefCDProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 QuantumZipper.RS RadTransfer
open InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar LQGMetric

attribute [local irreducible] completedAbsoluteCenter

/-- The normalized actual center-slab law has the independent completed
Brownian future jointly with its two initial angular coordinates. -/
theorem completed_center_restart_slab {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExitLaw p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V) (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0) {l b : ℝ} (hlb : l<b) :
    let P₀ := (ENNReal.ofReal (b-l))⁻¹ • J.restrict ((fun x=>centerValue x.1 p s) ⁻¹' Icc l b)
    let C (t : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      completedAbsoluteCenter p V z.1.1 z.2 t
    let A (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      (centerValue z.1.1 p s,z.1.1.X s)
    let F (u : ℝ≥0) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := C (s+u) z-C s z
    let hFc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (F · z) :=
      ((continuous_completedAbsoluteCenter p V z.1.1 z.2).comp
        (continuous_const.add NNReal.continuous_coe)).sub continuous_const
    let H := toCPath F hFc
    (P₀.prod ν).map (fun z=>(A z,H z))=((P₀.prod ν).map A).prod W := by
  intro P₀ C A F hFc H
  obtain ⟨hP₀,hPac,_⟩ := absolute_slab_kernel hJ hs hCenter hlb
  letI := hP₀
  have hGood : ∀ᵐ x∂P₀,x.1∈planeCont ∧ x.1.stoppedAt V ∧ s≤x.1.exitTime V :=
    hPac.ae_le (by
      filter_upwards [hJ.2.1,hs] with x hx ht
      exact ⟨continuous_stopped_plane hx.1 hx.2.1,hx.1,ht⟩)
  let F₀ := absoluteExitFiltration P₀ Prod.fst (hGood.mono fun _ hx=>hx.1)
  let G : Filtration ℝ≥0 (inferInstance : MeasurableSpace (PlaneRay×PlaneField)) :=
    ⟨fun t=>F₀ (s+t),fun u v huv=>F₀.mono (add_le_add_right (NNReal.coe_le_coe.2 huv) s),fun t=>F₀.le _⟩
  let T (x : PlaneRay×PlaneField) := ((planeContinuous x.1).exitTime V-s).toNNReal
  let N (t : ℝ≥0) (x : PlaneRay×PlaneField) := centerValue (planeContinuous x.1) p (s+min t (T x))
  let β := entranceFuture bilateralNoise s
  have hβm (t : ℝ≥0) : Measurable (β t) := (measurable_bilateralNoise _).sub (measurable_bilateralNoise _)
  have hβc (w : CPath×CPath) : Continuous (β · w) :=
    ((continuous_bilateralNoise w).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  have hβ0 (w : CPath×CPath) : β 0 w=0 := by simp [β,entranceFuture]
  let 𝓦 := Filtration.natural β (fun t=>(hβm t).stronglyMeasurable)
  have hβ := InteractingSLE.ZhanGT4.A1RefCD.isFilteredBrownianReal_natural
    (isBrownianReal_entranceFuture hν s) hβm
  let B₀ := complNoise (fun t x=>N t x-N 0 x) (fun t x=>min t (T x)) β
  have hBrown : IsFilteredBrownianReal (prodFiltration G 𝓦) B₀ (P₀.prod ν) :=
    absolute_slab_exp_completion hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
      hvar hlb (LocalTime.isFilteredPreBrownian_of_isFilteredBrownianReal hβ) hβc hβ0
  obtain ⟨hℓ,hN,hNc,hNe⟩ := stopped_center_read measurable_fst V p s hGood
  have hBc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (B₀ · z) :=
    (((hNc z.1).sub continuous_const).add (hβc z.2)).sub
      ((hβc z.2).comp (continuous_id.min continuous_const))
  obtain ⟨_,hX,_,_,hXeq⟩ := stopped_angles_read measurable_fst s (hGood.mono fun _ hx=>hx.1)
  let A₀ (z : (PlaneRay×PlaneField)×(CPath×CPath)) := (N 0 z.1,(planeContinuous z.1.1).X s)
  have hA₀m : Measurable[prodFiltration G 𝓦 0] A₀ := by
    have hm : Measurable[G 0] (fun x : PlaneRay×PlaneField=>(planeContinuous x.1).X s) := by
      simpa only [NNReal.coe_zero,add_zero] using (hX 0).measurable
    exact (((hN 0).measurable.prodMk hm).comp (measurable_fst : @Measurable
      ((PlaneRay×PlaneField)×(CPath×CPath)) (PlaneRay×PlaneField)
      (prodFiltration G 𝓦 0) (G 0) Prod.fst))
  have hJoint := filtered_wiener_joint hBrown hBc hA₀m hW hW0
  have hAeq : A₀=ᵐ[P₀.prod ν] A := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGood,Measure.quasiMeasurePreserving_fst.ae hNe] with z hg hn
    change A₀ z=A z
    rw [show N 0 z.1=centerValue z.1.1 p s by simpa [min_eq_left hg.2.2] using hn 0]
    simp [A₀,A,planeContinuous,hg.1]
  have hHeq : toCPath B₀ hBc=ᵐ[P₀.prod ν] H := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGood] with z hz
    apply Subtype.ext
    funext t
    have h := completedAbsoluteCenter_increment p V hz.1 hz.2.2 z.2 t
    change B₀ t z=C (s+t) z-C s z
    rw [h]
    simp [B₀,complNoise,N,T,planeContinuous,hz.1,β,min_eq_left (by positivity : (0:ℝ≥0)≤(z.1.1.exitTime V-s).toNNReal)]
  rw [←Measure.map_congr (hAeq.prodMk hHeq),←Measure.map_congr hAeq]
  exact hJoint


end IGBlueprint.Lib.N22_1
