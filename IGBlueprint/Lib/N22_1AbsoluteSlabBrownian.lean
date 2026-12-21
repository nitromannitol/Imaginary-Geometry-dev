import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.N22_1AbsoluteSlabKernel
import IGBlueprint.Lib.N22_1CenterBrownianClock
import IGBlueprint.Lib.N22_1CenterObservation
import IGBlueprint.Lib.N22_1StoppedTraceBound
import IGBlueprint.Lib.N22_1PlaneAmbientEnergy
import IGBlueprint.Lib.N22_1TraceAdmissible
import IGBlueprint.Lib.GivenOutput

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar

/-- On each finite early-center slab the actual stopped absolute
center is Brownian in the marked filtration, with a continuation
independent of the initial marked observation. -/
theorem absolute_slab_brownian {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExitLaw p V J) {s : ℝ}
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {a b : ℝ} (hab : a<b) :
    let C (x : PlaneRay×PlaneField) := centerValue x.1 p s
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict (C ⁻¹' Icc a b)
    let hPc : ∀ᵐ x∂P,x.1∈planeCont := (absolute_slab_kernel hJ hs hCenter hab).2.1.ae_le
      (hJ.2.1.mono fun x hx=>continuous_stopped_plane hx.1 hx.2.1)
    let F₀ := absoluteExitFiltration P Prod.fst hPc
    let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (PlaneRay×PlaneField)) :=
      ⟨fun t=>F₀ (s+t),fun u v huv=>F₀.mono (add_le_add_right (NNReal.coe_le_coe.2 huv) s),fun t=>F₀.le _⟩
    let T (x : PlaneRay×PlaneField) := ((planeContinuous x.1).exitTime V-s).toNNReal
    let N (t : ℝ≥0) (x : PlaneRay×PlaneField) := centerValue (planeContinuous x.1) p (s+min t (T x))
    ∃ Q : Measure (ℕ→ℝ),∃ _ : IsProbabilityMeasure Q,
      ∃ (𝓦 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ→ℝ)))
        (W : ℝ≥0→(PlaneRay×PlaneField)×(ℕ→ℝ)→ℝ),
      IsFilteredBrownianReal (prodFiltration F 𝓦) W (P.prod Q) ∧
      (∀ z,Continuous (W · z)) ∧ ∀ z t,t≤T z.1→W t z=N t z.1-N 0 z.1 := by
  intro C P hPc F₀ F T N
  obtain ⟨hP,hPac,hKernel⟩ := absolute_slab_kernel hJ hs hCenter hab
  letI := hP
  have hGood : ∀ᵐ x∂P,x.1∈planeCont ∧ x.1.stoppedAt V ∧ s≤x.1.exitTime V :=
    hPac.ae_le (by
      filter_upwards [hJ.2.1,hs] with x hx hxs
      exact ⟨continuous_stopped_plane hx.1 hx.2.1,hx.1,hxs⟩)
  obtain ⟨hℓ,hN,hNc,hNe⟩ := stopped_center_read measurable_fst V p s hGood
  have hTm : Measurable T := ((measurable_exitTime_version V).comp measurable_fst).sub_const s |>.real_toNNReal
  have hT : IsStoppingTime F (fun x=>(T x:WithTop ℝ≥0)) := by
    intro t
    change MeasurableSet[readSigma P (fun x : PlaneRay×PlaneField=>x.1.absolute (s+t))]
      {x | (T x:WithTop ℝ≥0)≤t}
    let D := (fun x : PlaneRay×PlaneField=>x.1.absolute (s+t)) ⁻¹' hitPast V
    have hDm : MeasurableSet[observed (fun x : PlaneRay×PlaneField=>x.1.absolute (s+t))] D :=
      MeasurableSpace.measurableSet_comap.2 ⟨_,measurableSet_hitPast V,rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨?_,D,hDm,?_⟩
    · exact measurableSet_le (WithTop.measurable_coe.comp hTm) measurable_const
    · filter_upwards [hGood] with x hx
      change (T x:WithTop ℝ≥0)≤t ↔ x.1.absolute (s+t)∈hitPast V
      rw [WithTop.coe_le_coe,hitPast_absolute_iff hx.1 hx.2.1.1 hx.2.1.2.1]
      change ((planeContinuous x.1).exitTime V-s).toNNReal≤t ↔ _
      rw [planeContinuous,if_pos hx.1,Real.toNNReal_le_iff_le_coe]
      constructor <;> intro hh <;> linarith
  choose A hA hAR K hK M hM hGiven hChar hRep using hKernel
  have hF (t : ℝ≥0) : F t=readSigma P (A t) := by
    have hEq := exit_clock_readSigma (P:=P) (R:=Prod.fst) (V:=V)
      (hGood.mono fun _ hx=>⟨hx.1,hx.2.1⟩) (s+t)
    change readSigma P (fun x : PlaneRay×PlaneField=>x.1.absolute (s+t))=_
    rw [←hEq]
    exact (N21_1Pair.disk_readSigma_congr (hAR t)).symm
  let D₀ := greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s
  let Y (x : PlaneRay×PlaneField) := x.2 (planeTest ψ)
  have hCap (t : ℝ≥0) : ∀ᵐ x∂P,s+((min t (T x):ℝ≥0):ℝ)=min (s+t) (x.1.exitTime V) := by
    filter_upwards [hGood] with x hx
    change s+((min t ((planeContinuous x.1).exitTime V-s).toNNReal:ℝ≥0):ℝ)=_
    rw [planeContinuous,if_pos hx.1,NNReal.coe_min,Real.coe_toNNReal _ (sub_nonneg.2 hx.2.2),add_min,add_sub_cancel]
  have hGeom (t : ℝ≥0) : ∀ᵐ x∂P,
      let u := min (s+t) (x.1.exitTime V)
      x.1.trace u⊆closedBall 0 B ∧ IsClosed (x.1.trace u) ∧ reciprocalDisk (x.1.trace u) u (x.1.inv u) := by
    filter_upwards [hPac.ae_le hJ.2.1] with x hx
    dsimp
    let u := min (s+t) (x.1.exitTime V)
    have hu : u≤x.1.exitTime V := min_le_right _ _
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.1.1 hu
    exact ⟨(stopped_capacity_upper hV hx.1 hx.2.1 hB hVB).2 _ hu,
      isClosed_trace _ _ hg.1 hg.2.2.1,(hg.2.2.2 _ le_rfl).2.1.1⟩
  have hVar (t : ℝ≥0) : ∀ᵐ x∂P,0≤D₀-((min t (T x):ℝ≥0):ℝ) := by
    filter_upwards [hGeom t,hCap t,hPac.ae_le hJ.2.1] with x hx hcap hg
    let u := min (s+t) (x.1.exitTime V)
    have hgu := N30_1PastGeometry.geometricTo_mono hg.2.1.1 (min_le_right (s+t) (x.1.exitTime V))
    let W : Window := ⟨x.1.outside u,hx.2.1.isOpen_compl⟩
    have hZ : ZBAdmissible W := trace_zbAdmissible_to hgu
    have hpos : 0≤greenCov (x.1.outside u) (planeTest ψ) (planeTest ψ) := by
      change 0≤greenCov (points W) (planeTest ψ) (planeTest ψ)
      rw [plane_ambient_cov_eq_inner hZ]
      exact real_inner_self_nonneg
    rw [center_variance hB hr hrB hδ hδr hx.1 hx.2.1 hx.2.2 ψ hψ0 hψ1 hsupp hrad] at hpos
    dsimp [D₀]
    linarith
  have hScalar (t : ℝ≥0) : ∃ L : Kernel MarkedHistory ℝ,∃ _ : IsMarkovKernel L,Given P (A t) Y L ∧
      ∀ᵐ x∂P,L (A t x)=gaussianReal (N t x) (D₀-((min t (T x):ℝ≥0):ℝ)).toNNReal := by
    letI := hK t
    obtain ⟨hL,hLaw⟩ := given_absolute_center p hB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
      (hGeom t) (hGiven t) (hChar t (planeTest ψ)) ((hRep t).mono fun _ hx=>hx.2)
    let L := (K t).map (fun g=>g (planeTest ψ))
    refine ⟨L,Kernel.IsMarkovKernel.map _ (measurable_distOn_apply _),hL,?_⟩
    filter_upwards [hLaw,hNe,hCap t] with x hx hn hc
    rw [hx,←hn t]
    congr 1
    apply congrArg Real.toNNReal
    dsimp [D₀]
    linarith
  have hCbound : ∀ᵐ x∂P,|N 0 x| ≤ max (|a|) (|b|) := by
    have hSlab : ∀ᵐ x∂P,C x∈Icc a b :=
      Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (((measurable_centerValue p s).comp measurable_fst) measurableSet_Icc))
    filter_upwards [hSlab,hGood] with x hx hg
    change |centerValue (planeContinuous x.1) p (s+min (0:ℝ≥0) (T x))|≤_
    rw [planeContinuous,if_pos hg.1,min_eq_left (by positivity : (0:ℝ≥0)≤T x),NNReal.coe_zero,add_zero]
    exact abs_le.2 ⟨by linarith [neg_abs_le a,le_max_left |a| |b|,hx.1],by linarith [le_abs_self b,le_max_right |a| |b|,hx.2]⟩
  exact center_brownian_from_gaussian_clock A hA hF hN hNc hT hℓ
    (fun t x=>by change centerValue _ _ (s+min (min t (T x)) (T x))=centerValue _ _ (s+min t (T x)); rw [min_assoc,min_self])
    hvar (le_trans (abs_nonneg a) (le_max_left _ _)) hCbound hVar hScalar

end IGBlueprint.Lib.N22_1
