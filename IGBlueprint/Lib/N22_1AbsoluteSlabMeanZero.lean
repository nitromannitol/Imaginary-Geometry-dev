import IGBlueprint.Lib.N22_1SlabMeanProcessData
import IGBlueprint.Lib.N22_1ConditionalFieldMean
import IGBlueprint.Lib.N22_1CommonPlaneTwistRead
import IGBlueprint.Lib.N22_1MeanDifferenceClock
import IGBlueprint.Lib.N22_1CompletedMeanDifferenceZero
import IGBlueprint.Lib.N22_1AbsoluteInnovationReader
import IGBlueprint.Lib.N22_1EarlyMeanAgreement
import IGBlueprint.Lib.N22_1AbsoluteSlabExpCompletion
import InteractingSLE.Spec.ZhanGT4.A1RefCDProduct

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 OneRad QuantumZipper.RS RadTransfer
open InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar

/-- Equal stopped ray laws with the actual conditional Gaussian field
data have the same tested conditional mean at each finite horizon
when the test was outside the initial hull. -/
theorem absolute_slab_mean_zero {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {a b : ℝ} (hab : a<b)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ}
    (hPre : ∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
      extendedDriver p (fun u=>completedAbsoluteCenter p V z.1.1 z.2 u) (fun u=>X u z) t=z.1.1.U t ∧
        (p.ρ≠0→X t z=z.1.1.X t))
    (hGap : ∀ᵐ z∂J.prod ν,p.ρ≠0→GoodGap p.q p.ρ p.μ (z.1.1.X s)
      (fun u=>completedAbsoluteCenter p V z.1.1 z.2 (s+u)-completedAbsoluteCenter p V z.1.1 z.2 s)
      (fun u=>X (s+u) z))
    (φ : PlaneTest) (hSupport : ∀ᵐ x∂J,tsupport φ⊆x.1.outside s)
    {Q : Measure (PlaneRay×PlaneField)} [IsProbabilityMeasure Q]
    (K L : ℝ≥0→Kernel MarkedHistory PlaneField) (M N : ℝ≥0→MarkedHistory→PlaneField)
    (hK : ∀ t,IsMarkovKernel (K t)) (hL : ∀ t,IsMarkovKernel (L t))
    (hM : ∀ t,Measurable (M t)) (hN : ∀ t,Measurable (N t)) :
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict ((fun x=>centerValue x.1 p s) ⁻¹' Icc a b)
    let A (t : ℝ≥0) := canonicalMarkedClock V s t
    let c (t : ℝ≥0) (e : PlaneRay) := centerValue e p (min (s+t) (e.exitTime V))
    let v (t : ℝ≥0) (e : PlaneRay) := greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-min (s+t) (e.exitTime V)
    P.map Prod.fst=Q.map Prod.fst→
    (∀ t,Given P (A t∘Prod.fst) Prod.snd (K t))→
    (∀ t,Given Q (A t∘Prod.fst) Prod.snd (L t))→
    (∀ t ζ,∀ᵐ x∂P,(K t (A t x.1)).map (fun g=>g ζ)=
      gaussianReal (M t (A t x.1) ζ) (greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) ζ ζ).toNNReal)→
    (∀ t ζ,∀ᵐ x∂Q,(L t (A t x.1)).map (fun g=>g ζ)=
      gaussianReal (N t (A t x.1) ζ) (greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) ζ ζ).toNNReal)→
    (∀ᵐ x∂P,Represents (M 0 (A 0 x.1)) (x.1.outside s) (x.1.mean p s))→
    (∀ᵐ x∂Q,Represents (N 0 (A 0 x.1)) (x.1.outside s) (x.1.mean p s))→
    (∀ t,∀ᵐ x∂P,M t (A t x.1) (planeTest ψ)=c t x.1 ∧
      greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) (planeTest ψ) (planeTest ψ)=v t x.1)→
    (∀ t,∀ᵐ x∂Q,N t (A t x.1) (planeTest ψ)=c t x.1)→
    Integrable (fun x=>x.2 φ) P→Integrable (fun x=>x.2 φ) Q→
    ∀ t,∀ᵐ x∂P,M t (A t x.1) φ=N t (A t x.1) φ := by
  intro P A c v hLaw hGivenP hGivenQ hCharP hCharQ hRepP hRepQ hCP hCQ hiP hiQ
  obtain ⟨hP,hPac,_⟩ := absolute_slab_kernel hJ hs hCenter hab
  letI := hP
  have hGood : ∀ᵐ x∂P,x.1∈planeCont ∧ x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
      (p.ρ=0→x.1.passiveTo (x.1.exitTime V)) ∧ s≤x.1.exitTime V :=
    hPac.ae_le (by
      filter_upwards [hJ.2.1,hs] with x hx hsx
      exact ⟨continuous_stopped_plane hx.1 hx.2.1,hx.1,hx.2.1,hx.2.2,hsx⟩)
  have hCont := hGood.mono fun _ hx=>hx.1
  let F₀ := absoluteExitFiltration P Prod.fst hCont
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (PlaneRay×PlaneField)) :=
    ⟨fun t=>F₀ (s+t),fun u v huv=>F₀.mono (add_le_add_right (NNReal.coe_le_coe.2 huv) s),fun t=>F₀.le _⟩
  let T (x : PlaneRay×PlaneField) := ((planeContinuous x.1).exitTime V-s).toNNReal
  let Y (t : ℝ≥0) (x : PlaneRay×PlaneField) := centerValue (planeContinuous x.1) p (s+min t (T x))
  let D (t : ℝ≥0) (x : PlaneRay×PlaneField) := M t (A t x.1) φ-N t (A t x.1) φ
  let D₀ := greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s
  have hA (t : ℝ≥0) : Measurable (A t) := measurable_canonicalMarkedClock V s t
  have hF (t : ℝ≥0) : F t=readSigma P (A t∘Prod.fst) := by
    have he := exit_clock_readSigma (hGood.mono fun _ hx=>⟨hx.1,hx.2.1⟩) (s+t)
    change readSigma P (fun x=>x.1.absolute (s+t))=_
    rw [←he]
    apply N21_1Pair.disk_readSigma_congr
    filter_upwards [hCont] with x hx
    exact (canonicalMarkedClock_eq V s t hx).symm
  obtain ⟨hℓ,hY,hYc,hYe⟩ := stopped_center_read measurable_fst V p s
    (hGood.mono fun _ hx=>⟨hx.1,hx.2.1,hx.2.2.2.2⟩)
  have hCap (t : ℝ≥0) : ∀ᵐ x∂P,s+((min t (T x):ℝ≥0):ℝ)=min (s+t) (x.1.exitTime V) := by
    filter_upwards [hGood] with x hx
    change s+((min t ((planeContinuous x.1).exitTime V-s).toNNReal:ℝ≥0):ℝ)=_
    rw [planeContinuous,if_pos hx.1,NNReal.coe_min,Real.coe_toNNReal _ (sub_nonneg.2 hx.2.2.2.2),add_min,add_sub_cancel]
  have hDi (t : ℝ≥0) : Integrable (D t) P := by
    letI := hK t
    letI := hL t
    have hp := conditional_field_mean ((hA t).comp measurable_fst) (K t) (hGivenP t) φ hiP (hCharP t φ)
    have hq := conditional_field_mean ((hA t).comp measurable_fst) (L t) (hGivenQ t) φ hiQ (hCharQ t φ)
    have hmi : Integrable (fun x=>M t (A t x.1) φ) P := integrable_condExp.congr hp
    have hni : Integrable (fun x=>N t (A t x.1) φ) Q := integrable_condExp.congr hq
    have hnm := ((measurable_distOn_apply φ).comp (hN t)).comp (hA t)
    have hni' := (integrable_map_measure hnm.aestronglyMeasurable measurable_fst.aemeasurable).2 hni
    rw [←hLaw] at hni'
    exact hmi.sub ((integrable_map_measure hnm.aestronglyMeasurable measurable_fst.aemeasurable).1 hni')
  let W (t : ℝ≥0) (e : PlaneRay) : Window :=
    if he : IsOpen (e.outside (min (s+t) (e.exitTime V))) then ⟨_,he⟩ else V
  have hW (t : ℝ≥0) : ∀ᵐ x∂P,points (W t x.1)=x.1.outside (min (s+t) (x.1.exitTime V)) ∧
      ZBAdmissible (W t x.1) ∧ (points (W t x.1)).Nonempty := by
    filter_upwards [hGood] with x hx
    let u := min (s+t) (x.1.exitTime V)
    have hu : u≤x.1.exitTime V := min_le_right _ _
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.2.1.1 hu
    have he : IsOpen (x.1.outside u) := (isClosed_trace _ _ hg.1 hg.2.2.1).isOpen_compl
    have hW' : W t x.1=⟨x.1.outside u,he⟩ := dif_pos he
    rw [hW']
    refine ⟨rfl,trace_zbAdmissible_to hg,⟨((B+1:ℝ):ℂ),?_⟩⟩
    intro hz
    have hh := (stopped_capacity_upper hV hx.2.1 hx.2.2.1 hB hVB).2 _ hu hz
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<B+1)] at hh
    linarith
  have hWQ (t : ℝ≥0) : ∀ᵐ x∂Q,points (W t x.1)=x.1.outside (min (s+t) (x.1.exitTime V)) ∧
      ZBAdmissible (W t x.1) ∧ (points (W t x.1)).Nonempty :=
    ae_transfer_ray_predicate hCont hLaw (A:=fun e=>points (W t e)=e.outside (min (s+t) (e.exitTime V)) ∧
      ZBAdmissible (W t e) ∧ (points (W t e)).Nonempty) (hW t)
  -- The remaining assembly uses the normalized clock, the actual
  -- independent continuation, and the deterministic innovation reader.
  have hTw' (a₀ : ℝ) (t : ℝ≥0) : ∃ (z : MarkedHistory→ℂ) (c' : MarkedHistory→ℝ),Measurable z ∧ Measurable c' ∧
      (∀ᵐ x∂P,z (A t x.1)=cis (a₀*Y t x)*(Real.exp (-(a₀^2*(D₀-(min t (T x):ℝ)))/2):ℂ)) ∧
      P[fun x=>cis (a₀*x.2 (planeTest ψ))*(I*(x.2 φ:ℂ))|readSigma P (A t∘Prod.fst)]=ᵐ[P]
        (fun x=>z (A t x.1)*(I*(M t (A t x.1) φ:ℂ)-(c' (A t x.1):ℂ))) ∧
      Q[fun x=>cis (a₀*x.2 (planeTest ψ))*(I*(x.2 φ:ℂ))|readSigma Q (A t∘Prod.fst)]=ᵐ[Q]
        fun x=>z (A t x.1)*(I*(N t (A t x.1) φ:ℂ)-(c' (A t x.1):ℂ)) := by
    letI := hK t
    letI := hL t
    have hGP (ζ : PlaneTest) : ∀ᵐ x∂P,(K t (A t x.1)).map (fun g=>g ζ)=
        gaussianReal (M t (A t x.1) ζ) (greenCov (points (W t x.1)) ζ ζ).toNNReal := by
      filter_upwards [hW t,hCharP t ζ] with x hx hh
      rwa [hx.1]
    have hGQ (ζ : PlaneTest) : ∀ᵐ x∂Q,(L t (A t x.1)).map (fun g=>g ζ)=
        gaussianReal (N t (A t x.1) ζ) (greenCov (points (W t x.1)) ζ ζ).toNNReal := by
      filter_upwards [hWQ t,hCharQ t ζ] with x hx hh
      rwa [hx.1]
    have hv : ∀ᵐ x∂P,greenCov (points (W t x.1)) (planeTest ψ) (planeTest ψ)=v t x.1 := by
      filter_upwards [hW t,hCP t] with x hx hh
      rw [hx.1]
      exact hh.2
    obtain ⟨z,c',hz,hc,hzP,htP,htQ⟩ := common_plane_twist_read hCont hLaw (hA t) (W t)
      ((hW t).mono fun _ hx=>hx.2) ((hWQ t).mono fun _ hx=>hx.2)
      (K t) (L t) (hGivenP t) (hGivenQ t) (hM t) (hN t) hGP hGQ
      φ (planeTest ψ) hiP hiQ (c t) (v t) ((hCP t).mono fun _ hx=>hx.1) (hCQ t) hv a₀
    refine ⟨z,c',hz,hc,?_,htP,htQ⟩
    filter_upwards [hzP,hYe,hCap t] with x hx hy hc
    have hy' : Y t x=c t x.1 := hy t
    rw [hx,hy']
    have hv' : v t x.1=D₀-(min t (T x):ℝ) := by
      dsimp only [v,D₀]
      rw [←hc]
      simp only [NNReal.coe_min]
      ring
    rw [hv']
  let z (a₀ : ℝ) (x : PlaneRay×PlaneField) := cis (a₀*x.2 (planeTest ψ))*(I*(x.2 φ:ℂ))
  have hzi (a₀ : ℝ) {R : Measure (PlaneRay×PlaneField)} (hi : Integrable (fun x=>x.2 φ) R) :
      Integrable (z a₀) R :=
    (hi.ofReal.const_mul I).bdd_mul
      (N21_2.continuous_cis.measurable.comp (((measurable_distOn_apply _).comp measurable_snd).const_mul a₀)).aestronglyMeasurable
      (c:=1) (ae_of_all _ fun x=>by rw [IGBlueprint.Lib.norm_cis])
  obtain ⟨hD,hDM⟩ := mean_difference_clock measurable_fst hLaw hA
    (fun u v huv=>observed_canonicalMarkedClock_mono V s huv) hF
    (fun t q=>M t q φ) (fun t q=>N t q φ)
    (fun t=>(measurable_distOn_apply φ).comp (hM t)) (fun t=>(measurable_distOn_apply φ).comp (hN t))
    hY hℓ (fun a₀=>hzi a₀ hiP) (fun a₀=>hzi a₀ hiQ) D₀ hTw' hDi
  have hzero : D 0=ᵐ[P] 0 := by
    have hContQ : ∀ᵐ x∂Q,x.1∈planeCont :=
      ae_transfer_ray_predicate hCont hLaw (A:=fun e=>e∈planeCont) hCont
    have h := ae_transfer_ray_predicate hContQ hLaw.symm
      (A:=fun e=>Represents (N 0 (A 0 e)) (e.outside s) (e.mean p s)) hRepQ
    filter_upwards [hRepP,h,hPac.ae_le hSupport] with x hp hq hsx
    exact sub_eq_zero.2 (early_mean_agreement φ hsx hp hq)
  let β := entranceFuture bilateralNoise s
  have hβm (t : ℝ≥0) : Measurable (β t) := (measurable_bilateralNoise _).sub (measurable_bilateralNoise _)
  have hβc (w : CPath×CPath) : Continuous (β · w) :=
    ((continuous_bilateralNoise w).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  have hβ0 (w : CPath×CPath) : β 0 w=0 := by simp [β,entranceFuture]
  let G := Filtration.natural β (fun t=>(hβm t).stronglyMeasurable)
  have hβ := InteractingSLE.ZhanGT4.A1RefCD.isFilteredBrownianReal_natural
    (isBrownianReal_entranceFuture hν s) hβm
  have hβpre := LocalTime.isFilteredPreBrownian_of_isFilteredBrownianReal hβ
  let B₀ := complNoise (fun t x=>Y t x-Y 0 x) (fun t x=>min t (T x)) β
  have hBrown : IsFilteredBrownianReal (prodFiltration F G) B₀ (P.prod ν) :=
    absolute_slab_exp_completion hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
      hvar hab hβpre hβc hβ0
  have hBc (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (B₀ · z) :=
    (((hYc z.1).sub continuous_const).add (hβc z.2)).sub ((hβc z.2).comp (continuous_id.min continuous_const))
  let C (u : ℝ) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := completedAbsoluteCenter p V z.1.1 z.2 u
  have hInit : ∀ᵐ z∂P.prod ν,C s z=centerValue z.1.1 p s := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGood] with z hz
    simp [C,completedAbsoluteCenter,extendedCenter,planeContinuous,hz.1,min_eq_left hz.2.2.2.2]
  have hRead : ∀ᵐ z∂P.prod ν,∀ u : ℝ≥0,B₀ u z-B₀ 0 z=C (s+u) z-C s z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGood] with z hz u
    change B₀ u z-B₀ 0 z=completedAbsoluteCenter p V z.1.1 z.2 (s+u)-
      completedAbsoluteCenter p V z.1.1 z.2 s
    rw [completedAbsoluteCenter_increment p V hz.1 hz.2.2.2.2]
    simp [B₀,complNoise,Y,T,planeContinuous,hz.1,β,hβ0]
  intro t
  have hProdAC := hPac.prod (Measure.AbsolutelyContinuous.rfl : ν≪ν)
  obtain ⟨f,hf,hfRead⟩ := absolute_innovation_reader hp
    (Measure.quasiMeasurePreserving_fst.ae hGood) hInit (hProdAC.ae_le hPre) (hProdAC.ae_le hGap)
    (fun u=>(hBrown.2.1 u).mono ((prodFiltration F G).le _) le_rfl) hBc hRead t
    (fun q=>M t q φ-N t q φ) (((measurable_distOn_apply φ).comp (hM t)).sub ((measurable_distOn_apply φ).comp (hN t)))
  let A₀ (z : (PlaneRay×PlaneField)×(CPath×CPath)) := encodePlane (A 0 z.1.1).2
  have hA₀ : Measurable[prodFiltration F G 0] A₀ := by
    have h : Measurable (fun q : MarkedHistory=>encodePlane q.2) := measurable_encodePlane.comp measurable_snd
    have hh : Measurable[F 0] (fun x : PlaneRay×PlaneField=>encodePlane (A 0 x.1).2) := by
      rw [hF]
      exact measurable_readSigma P h (h.comp ((hA 0).comp measurable_fst)) (fun _=>rfl)
    exact hh.comp (measurable_fst : @Measurable _ _ (prodFiltration F G 0) (F 0) Prod.fst)
  have h := completed_mean_difference_zero (fun u=>(hY u).sub ((hY 0).mono (F.mono bot_le))) hD hDi hℓ hβpre hβc
    hBrown hDM hzero hBc t hA₀ f hf hfRead
  exact h.mono fun x hx=>sub_eq_zero.1 hx

end IGBlueprint.Lib.N22_1
