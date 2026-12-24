import IGBlueprint.Lib.N80_5FinJnEru3

/-! # Node 80.5: `ExteriorRayUnique`: uniqueness of node 22.1 for the path, exterior form (4 of 5)

Taken over from the other group, `80.5/ExteriorRayUnique.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal Real Classical

section

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex

open scoped NNReal ENNReal Real Classical

open LQGMetric

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 OneRad QuantumZipper.RS RadTransfer

open InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar

/-- Equal stopped ray laws with the actual conditional Gaussian field
data have the same tested conditional mean at each finite horizon
when the test was outside the initial hull. -/
theorem absolute_slab_mean_zero {Θ : Set ℂ} {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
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
    (φ : PlaneTest) (hφΘ : tsupport φ⊆Θ) (hSupport : ∀ᵐ x∂J,tsupport φ⊆x.1.outside s)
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
    (∀ t (ζ : PlaneTest),tsupport ζ⊆Θ→∀ᵐ x∂P,(K t (A t x.1)).map (fun g=>g ζ)=
      gaussianReal (M t (A t x.1) ζ) (greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) ζ ζ).toNNReal)→
    (∀ t (ζ : PlaneTest),tsupport ζ⊆Θ→∀ᵐ x∂Q,(L t (A t x.1)).map (fun g=>g ζ)=
      gaussianReal (N t (A t x.1) ζ) (greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) ζ ζ).toNNReal)→
    (∀ᵐ x∂P,Represents (M 0 (A 0 x.1)) Θ (x.1.mean p s))→
    (∀ᵐ x∂Q,Represents (N 0 (A 0 x.1)) Θ (x.1.mean p s))→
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
    have hp := conditional_field_mean ((hA t).comp measurable_fst) (K t) (hGivenP t) φ hiP (hCharP t φ hφΘ)
    have hq := conditional_field_mean ((hA t).comp measurable_fst) (L t) (hGivenQ t) φ hiQ (hCharQ t φ hφΘ)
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
    have hGP (ζ : PlaneTest) (hζ : tsupport ζ⊆Θ) : ∀ᵐ x∂P,(K t (A t x.1)).map (fun g=>g ζ)=
        gaussianReal (M t (A t x.1) ζ) (greenCov (points (W t x.1)) ζ ζ).toNNReal := by
      filter_upwards [hW t,hCharP t ζ hζ] with x hx hh
      rwa [hx.1]
    have hGQ (ζ : PlaneTest) (hζ : tsupport ζ⊆Θ) : ∀ᵐ x∂Q,(L t (A t x.1)).map (fun g=>g ζ)=
        gaussianReal (N t (A t x.1) ζ) (greenCov (points (W t x.1)) ζ ζ).toNNReal := by
      filter_upwards [hWQ t,hCharQ t ζ hζ] with x hx hh
      rwa [hx.1]
    have hv : ∀ᵐ x∂P,greenCov (points (W t x.1)) (planeTest ψ) (planeTest ψ)=v t x.1 := by
      filter_upwards [hW t,hCP t] with x hx hh
      rw [hx.1]
      exact hh.2
    obtain ⟨z,c',hz,hc,hzP,htP,htQ⟩ := common_plane_twist_read hCont hLaw (hA t) (W t)
      ((hW t).mono fun _ hx=>hx.2) ((hWQ t).mono fun _ hx=>hx.2)
      (K t) (L t) (hGivenP t) (hGivenQ t) (hM t) (hN t) hGP hGQ
      φ (planeTest ψ) hφΘ (planeTest_sub hB (hδr.trans_le hrB) ψ hsupp) hiP hiQ (c t) (v t) ((hCP t).mono fun _ hx=>hx.1) (hCQ t) hv a₀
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
      (A:=fun e=>Represents (N 0 (A 0 e)) Θ (e.mean p s)) hRepQ
    filter_upwards [hRepP,h,hPac.ae_le hSupport] with x hp hq hsx
    exact sub_eq_zero.2 ((hp φ hφΘ).trans (hq φ hφΘ).symm)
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

end IGBlueprint.Lib.N22_1.Ext

end

section

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- Use the same record function on any absolute law. The original
conditional kernels and means apply to this canonical version. -/
theorem absolute_slab_canonical_kernel {Θ : Set ℂ} {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExtLaw Θ p V J) {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    {a b : ℝ} (hab : a<b) :
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict
      ((fun x=>centerValue x.1 p s) ⁻¹' Icc a b)
    IsProbabilityMeasure P ∧ P≪J ∧
    ∀ t : ℝ≥0,∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,
      ∃ M : MarkedHistory→PlaneField,Measurable M ∧
        Given P (canonicalMarkedClock V s t ∘ Prod.fst) Prod.snd K ∧
        (∀ φ : PlaneTest,tsupport φ⊆Θ→∀ᵐ x∂P,(K (canonicalMarkedClock V s t x.1)).map (fun g=>g φ)=
          gaussianReal (M (canonicalMarkedClock V s t x.1) φ)
            (greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) φ φ).toNNReal) ∧
        ∀ᵐ x∂P,x.1.hasBanks p (min (s+t) (x.1.exitTime V)) ∧
          Represents (M (canonicalMarkedClock V s t x.1)) Θ
            (x.1.mean p (min (s+t) (x.1.exitTime V))) := by
  intro P
  obtain ⟨hP,hPac,hK⟩ := absolute_slab_kernel hJ hs hCenter hab
  refine ⟨hP,hPac,?_⟩
  intro t
  obtain ⟨A,hA,hObs,K,hK,M,hM,hGiven,hChar,hRep⟩ := hK t
  have hEq : A=ᵐ[P] canonicalMarkedClock V s t∘Prod.fst := by
    filter_upwards [hObs,hPac.ae_le hJ.2.1] with x hx hg
    change A x=canonicalMarkedClock V s t x.1
    rw [canonicalMarkedClock_eq V s t (continuous_stopped_plane hg.1 hg.2.1)]
    exact hx
  refine ⟨K,hK,M,hM,RMk.given_congr hGiven hEq EventuallyEq.rfl,?_,?_⟩
  · intro φ hφ
    filter_upwards [hEq,hChar φ hφ] with x hx hc
    change A x=canonicalMarkedClock V s t x.1 at hx
    rwa [←hx]
  · filter_upwards [hEq,hRep] with x hx hc
    change A x=canonicalMarkedClock V s t x.1 at hx
    rwa [←hx]

end IGBlueprint.Lib.N22_1.Ext

end

section

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal Real

open LQGMetric

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

/-- On a finite slab the conditional center data and integrability
of every compact plane evaluation follow from the actual Gaussian law. -/
theorem slab_mean_process_data {Θ : Set ℂ} {Ω : Type} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P₀)
    {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
    (hField : J.map Prod.snd=(P₀.prod volume).map (model 1 h))
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {a b : ℝ} (hab : a<b) :
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict ((fun x=>centerValue x.1 p s) ⁻¹' Icc a b)
    let A (t : ℝ≥0) := canonicalMarkedClock V s t
    let c (t : ℝ≥0) (e : PlaneRay) := centerValue e p (min (s+t) (e.exitTime V))
    let v (t : ℝ≥0) (e : PlaneRay) := greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-min (s+t) (e.exitTime V)
    ∃ (K : ℝ≥0→Kernel MarkedHistory PlaneField) (M : ℝ≥0→MarkedHistory→PlaneField),
      (∀ t,IsMarkovKernel (K t)) ∧ (∀ t,Measurable (M t)) ∧
      (∀ t,Given P (A t∘Prod.fst) Prod.snd (K t)) ∧
      (∀ t (φ : PlaneTest),tsupport φ⊆Θ→∀ᵐ x∂P,(K t (A t x.1)).map (fun g=>g φ)=
        gaussianReal (M t (A t x.1) φ) (greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) φ φ).toNNReal) ∧
      (∀ t,∀ᵐ x∂P,Represents (M t (A t x.1)) Θ
        (x.1.mean p (min (s+t) (x.1.exitTime V)))) ∧
      (∀ t,∀ᵐ x∂P,M t (A t x.1) (planeTest ψ)=c t x.1 ∧
        greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) (planeTest ψ) (planeTest ψ)=v t x.1 ∧ 0≤v t x.1) ∧
      ∀ φ : PlaneTest,Integrable (fun x=>x.2 φ) P := by
  intro P A c v
  obtain ⟨hP,hPac,hKernel⟩ := absolute_slab_canonical_kernel hJ hs hCenter hab
  letI := hP
  choose K hK M hM hGiven hChar hRep using hKernel
  have hData (t : ℝ≥0) : ∀ᵐ x∂P,M t (A t x.1) (planeTest ψ)=c t x.1 ∧
      greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) (planeTest ψ) (planeTest ψ)=v t x.1 ∧ 0≤v t x.1 := by
    filter_upwards [hPac.ae_le hJ.2.1,hRep t] with x hx hm
    let u := min (s+t) (x.1.exitTime V)
    have hu : u≤x.1.exitTime V := min_le_right _ _
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.1.1 hu
    exact center_eval_ext hg hm.2 hB hr hrB hδ hδr
      ((stopped_capacity_upper hV hx.1 hx.2.1 hB hVB).2 _ hu) ψ hψ0 hψ1 hsupp hrad
      (planeTest_sub hB (hδr.trans_le hrB) ψ hsupp)
  refine ⟨K,M,hK,hM,hGiven,hChar,fun t=>(hRep t).mono fun _ hx=>hx.2,hData,?_⟩
  let α := planeTest ψ
  let L := (K 0).map (fun g=>g α)
  letI := hK 0
  letI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ (measurable_distOn_apply α)
  have hL : Given P (A 0∘Prod.fst) (fun x=>x.2 α) L :=
    N20_0.given_kernel_congr (N29_2.given_comp_output (hGiven 0) (measurable_distOn_apply α))
      (ae_of_all _ fun z=>(Kernel.map_apply _ (measurable_distOn_apply α) z).symm)
  let D₀ := greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s
  have hGauss : ∀ᵐ x∂P,L (A 0 x.1)=gaussianReal (centerValue x.1 p s) D₀.toNNReal := by
    filter_upwards [hData 0,hChar 0 α (planeTest_sub hB (hδr.trans_le hrB) ψ hsupp),hPac.ae_le hs] with x hd hc hsx
    rw [show L (A 0 x.1)=(K 0 (A 0 x.1)).map (fun g=>g α) from Kernel.map_apply _ (measurable_distOn_apply α) _,
      hc,hd.1,hd.2.1]
    simp [c,v,D₀,min_eq_left hsx]
  have hSlab : ∀ᵐ x∂P,centerValue x.1 p s∈Icc a b :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (((measurable_centerValue p s).comp measurable_fst) measurableSet_Icc))
  have hBound : ∀ᵐ x∂P,|centerValue x.1 p s| ≤ max |a| |b| ∧ (D₀.toNNReal:ℝ)≤D₀ := by
    filter_upwards [hSlab] with x hx
    refine ⟨abs_le.2 ⟨by linarith [neg_abs_le a,le_max_left |a| |b|,hx.1],
      by linarith [le_abs_self b,le_max_right |a| |b|,hx.2]⟩,?_⟩
    rw [Real.coe_toNNReal _ hvar]
  have hY := memLp_of_bounded_gaussian_given ((measurable_canonicalMarkedClock V s 0).comp measurable_fst)
    L hL (le_trans (abs_nonneg a) (le_max_left _ _)) hvar hGauss hBound
  have hc : (ENNReal.ofReal (b-a))⁻¹≠∞ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_ne_zero_iff.2 (sub_pos.2 hab))
  have hDom : P≤(ENNReal.ofReal (b-a))⁻¹ • J := by
    apply Measure.le_iff.2
    intro S hS
    change ((ENNReal.ofReal (b-a))⁻¹ • J.restrict ((fun x=>centerValue x.1 p s) ⁻¹' Icc a b)) S≤_
    rw [Measure.smul_apply,Measure.smul_apply]
    gcongr <;> exact Measure.restrict_le_self
  exact slab_all_tests_integrable hh hField hc hDom (mass_planeTest ψ |>.trans hψ1) hY

end IGBlueprint.Lib.N22_1.Ext

end

section

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex

open scoped NNReal ENNReal Real

open LQGMetric

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 OneRad QuantumZipper.RS

/-- The actual terminal characteristic over every ray event agrees
on each normalized finite center slab for an initially exterior test. -/
theorem absolute_slab_char_comparison {Θ : Set ℂ} {Ω : Type} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P₀)
    {p : Seed} (hp : p.good) {V : Window} {J J' : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExtLaw Θ p V J) (hJ' : AbsoluteExtLaw Θ p V J')
    (hField : J.map Prod.snd=(P₀.prod volume).map (model 1 h))
    (hField' : J'.map Prod.snd=(P₀.prod volume).map (model 1 h))
    (hRay : J.map Prod.fst=J'.map Prod.fst)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V) (hs' : ∀ᵐ x∂J',s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hCenter' : J'.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hvar : 0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν)
    {X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ}
    (hPre : ∀ᵐ z∂J.prod ν,∀ t : ℝ,t≤z.1.1.exitTime V→
      extendedDriver p (fun u=>completedAbsoluteCenter p V z.1.1 z.2 u) (fun u=>X u z) t=z.1.1.U t ∧
        (p.ρ≠0→X t z=z.1.1.X t))
    (hGap : ∀ᵐ z∂J.prod ν,p.ρ≠0→GoodGap p.q p.ρ p.μ (z.1.1.X s)
      (fun u=>completedAbsoluteCenter p V z.1.1 z.2 (s+u)-completedAbsoluteCenter p V z.1.1 z.2 s)
      (fun u=>X (s+u) z))
    (φ : PlaneTest) (hφΘ : tsupport φ⊆Θ) (hSupport : ∀ᵐ x∂J,tsupport φ⊆x.1.outside s)
    {a b : ℝ} (hab : a<b) :
    let C (x : PlaneRay×PlaneField) := centerValue x.1 p s
    let P := (ENNReal.ofReal (b-a))⁻¹ • J.restrict (C ⁻¹' Icc a b)
    let Q := (ENNReal.ofReal (b-a))⁻¹ • J'.restrict (C ⁻¹' Icc a b)
    ∀ S : Set PlaneRay,MeasurableSet S→
      ∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂P=∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂Q := by
  intro C P Q S hS
  obtain ⟨hP,hPac,_⟩ := absolute_slab_kernel hJ hs hCenter hab
  obtain ⟨hQ,hQac,_⟩ := absolute_slab_kernel hJ' hs' hCenter' hab
  letI := hP
  letI := hQ
  have hLaw : P.map Prod.fst=Q.map Prod.fst := by
    let E := (fun e=>centerValue e p s) ⁻¹' Icc a b
    have hE : MeasurableSet E := measurable_centerValue p s measurableSet_Icc
    change (((ENNReal.ofReal (b-a))⁻¹ • J.restrict (Prod.fst ⁻¹' E)).map Prod.fst)=
      (((ENNReal.ofReal (b-a))⁻¹ • J'.restrict (Prod.fst ⁻¹' E)).map Prod.fst)
    rw [Measure.map_smul,Measure.map_smul,←Measure.restrict_map measurable_fst hE,
      ←Measure.restrict_map measurable_fst hE,hRay] <;> exact measurable_fst.aemeasurable
  obtain ⟨K,M,hK,hM,hGivenP,hCharP,hRepP,hCP,hiP⟩ := slab_mean_process_data hh hJ hField hs hCenter
    hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad hvar hab
  obtain ⟨L,N,hL,hN,hGivenQ,hCharQ,hRepQ,hCQ,hiQ⟩ := slab_mean_process_data hh hJ' hField' hs' hCenter'
    hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad hvar hab
  let A (t : ℝ≥0) := canonicalMarkedClock V s t
  have hRP : ∀ᵐ x∂P,Represents (M 0 (A 0 x.1)) Θ (x.1.mean p s) := by
    filter_upwards [hRepP 0,hPac.ae_le hs] with x hx hsx
    simpa only [NNReal.coe_zero,add_zero,min_eq_left hsx] using hx
  have hRQ : ∀ᵐ x∂Q,Represents (N 0 (A 0 x.1)) Θ (x.1.mean p s) := by
    filter_upwards [hRepQ 0,hQac.ae_le hs'] with x hx hsx
    simpa only [NNReal.coe_zero,add_zero,min_eq_left hsx] using hx
  have hMean := absolute_slab_mean_zero hp hJ hs hCenter hV hB hVB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
    hvar hab hν hPre hGap φ hφΘ hSupport K L M N hK hL hM hN hLaw hGivenP hGivenQ hCharP hCharQ hRP hRQ
    (fun t=>(hCP t).mono fun _ hx=>⟨hx.1,hx.2.1⟩) (fun t=>(hCQ t).mono fun _ hx=>hx.1) (hiP φ) (hiQ φ)
  let H := (Real.log B-s).toNNReal
  have hRead (J₀ : Measure (PlaneRay×PlaneField)) (hJ₀ : AbsoluteExtLaw Θ p V J₀) :
      ∀ᵐ x∂J₀,(A H x.1).2=x.1 := by
    filter_upwards [hJ₀.2.1] with x hx
    have hcap : x.1.exitTime V ≤ s+H := by
      have hh := (stopped_capacity_upper hV hx.1 hx.2.1 hB hVB).1
      have h' := Real.le_coe_toNNReal (Real.log B-s)
      linarith
    rw [show A H x.1=canonicalMarkedClock V s H x.1 from rfl,
      canonicalMarkedClock_eq V s H (continuous_stopped_plane hx.1 hx.2.1),min_eq_right hcap]
    exact hx.1.2.2
  have hCont : ∀ᵐ x∂P,x.1∈planeCont := hPac.ae_le (hJ.2.1.mono fun _ hx=>continuous_stopped_plane hx.1 hx.2.1)
  have hCharQ' : ∀ᵐ x∂P,(L H (A H x.1)).map (fun g=>g φ)=
      gaussianReal (N H (A H x.1) φ) (greenCov (x.1.outside (min (s+H) (x.1.exitTime V))) φ φ).toNNReal := by
    have hContQ : ∀ᵐ x∂Q,x.1∈planeCont :=
      ae_transfer_ray_predicate hCont hLaw (A:=fun e=>e∈planeCont) hCont
    exact ae_transfer_ray_predicate hContQ hLaw.symm
      (A:=fun e=>(L H (A H e)).map (fun g=>g φ)=
        gaussianReal (N H (A H e) φ) (greenCov (e.outside (min (s+H) (e.exitTime V))) φ φ).toNNReal)
      (hCharQ H φ hφΘ)
  have hEq : ∀ᵐ x∂P,(K H (A H x.1)).map (fun g=>g φ)=(L H (A H x.1)).map (fun g=>g φ) := by
    filter_upwards [hCharP H φ hφΘ,hCharQ',hMean H] with x hp hq hm
    rw [hp,hq,hm]
  letI := hK H
  letI := hL H
  exact terminal_slab_char hCont hLaw (measurable_canonicalMarkedClock V s H) measurable_snd
    (hPac.ae_le (hRead J hJ)) (hQac.ae_le (hRead J' hJ')) (hGivenP H) (hGivenQ H) φ hEq S hS

end IGBlueprint.Lib.N22_1.Ext

end

section

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex

open scoped NNReal ENNReal Real

open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N22_1.Ext

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 QuantumZipper.RS QuantumZipper.CA.Koebe RadTransfer

theorem early_cuts_ext {U V : Window} (hV : exitWindow V U) (base R : ℝ) :
    ∃ (B δ s : ℝ) (a f g : TestOn puncPlane),
      0<B ∧ R≤B ∧ points V⊆closedBall 0 B ∧ 0<δ ∧ δ<B⁻¹ ∧
      (∀ z,0≤a z) ∧ (∫ z,a z)=1 ∧ (∀ z,δ<‖z‖→a z=0) ∧
      (∀ (c : Circle) z,a (c*z)=a z) ∧ (∀ z,f z=a z*z.re) ∧ (∀ z,g z=a z*z.im) ∧
      0<∫ z,a z*‖z‖^2 ∧ s<base ∧
      0<greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-s ∧
      ∀ e : PlaneRay,e.stoppedAt V→e.admissibleTo (e.exitTime V)→s≤e.exitTime V := by
  obtain ⟨B₀,hB₀⟩ := (hV.2.2.1.isBounded.subset subset_closure).subset_closedBall (0:ℂ)
  let B := max (max B₀ 1) R
  have hB : 0<B := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  have hVB : points V⊆closedBall 0 B := hB₀.trans (closedBall_subset_closedBall ((le_max_left _ _).trans (le_max_left _ _)))
  obtain ⟨a,f,g,δ,hδ,hδB,ha0,ha,has,har,hfr,hgi,hC⟩ := exists_exterior_mode_tests hB
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.1 V.isOpen 0 hV.1
  let s := min (min base (Real.log (r*koebeCovConst))) (greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹)-1
  refine ⟨B,δ,s,a,f,g,hB,le_max_right _ _,hVB,hδ,hδB,ha0,ha,has,har,hfr,hgi,hC,?_,?_,?_⟩
  · dsimp [s]
    linarith [min_le_left (min base (Real.log (r*koebeCovConst))) (greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹),
      min_le_left base (Real.log (r*koebeCovConst))]
  · dsimp [s]
    linarith [min_le_right (min base (Real.log (r*koebeCovConst))) (greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹)]
  · intro e he hg
    have h := capacity_lower_of_exit hr hrV he hg.1
    dsimp [s]
    linarith [min_le_left (min base (Real.log (r*koebeCovConst))) (greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹),
      min_le_right base (Real.log (r*koebeCovConst))]

theorem center_marginal_ext {Θ : Set ℂ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : Measurable h)
    {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExtLaw Θ p V J)
    (hField : J.map Prod.snd=(P.prod volume).map (model 1 h))
    (hV : 0∈points V) {B r δ s : ℝ} (hB : 0<B) [Fact (∀ z : ℂ,B<‖z‖→z∈Θ)] (hVB : points V⊆closedBall 0 B)
    (hr : 0<r) (hrB : r≤B⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z)
    (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hvar : 0<greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s) :
    J.map (fun x=>centerValue x.1 p s)=volume := by
  have hΘ : tsupport (planeTest ψ)⊆Θ := planeTest_sub hB (hδr.trans_le hrB) ψ hsupp
  have hCont : ∀ᵐ x∂J,x.1∈planeCont := hJ.2.1.mono fun x hx=>continuous_stopped_plane hx.1 hx.2.1
  -- The fixed time is a record stop even on an infinite intensity.
  have hτ : RecordStop (J.map Prod.fst) PlaneRay.absolute (fun _=>s) := by
    refine ⟨aemeasurable_const,?_⟩
    intro t
    by_cases hst : s≤t
    · exact ⟨univ,MeasurableSet.univ,ae_of_all _ fun _=>by simp [hst]⟩
    · exact ⟨∅,@MeasurableSet.empty PlaneRay (observed (fun e : PlaneRay=>e.absolute t)),ae_of_all _ fun _=>by simp [hst]⟩
  obtain ⟨_,K,hK,M,hM,hGiven,hChar,hRep⟩ := hJ.2.2 _ hτ hs
  letI := hK
  let H := markedObservation (fun _=>s)
  let N (x : PlaneRay×PlaneField) := centerValue x.1 p s
  let Y (x : PlaneRay×PlaneField) := x.2 (planeTest ψ)
  have hGeom : ∀ᵐ x∂J,x.1.trace s⊆closedBall 0 B ∧ IsClosed (x.1.trace s) ∧
      reciprocalDisk (x.1.trace s) s (x.1.inv s) := by
    filter_upwards [hJ.2.1,hs] with x hx hxs
    have hg := N30_1PastGeometry.geometricTo_mono hx.2.1.1 hxs
    exact ⟨(stopped_capacity_upper hV hx.1 hx.2.1 hB hVB).2 _ hxs,
      isClosed_trace _ _ hg.1 hg.2.2.1,(hg.2.2.2 _ le_rfl).2.1.1⟩
  obtain ⟨hGY,hLaw⟩ := given_center_ext p hB hr hrB hδ hδr ψ hψ0 hψ1 hsupp hrad
    hGeom hGiven (hChar (planeTest ψ) hΘ) (hRep.mono fun _ hx=>hx.2) hΘ
  let C (z : MarkedHistory) := centerValue z.2 p s
  have hC : Measurable C := (measurable_centerValue p s).comp measurable_snd
  have hN : N=ᵐ[J] C∘H := ae_of_all _ fun x=>by
    change centerValue x.1 p s=centerValue (x.1.absolute s) p s
    simp [centerValue_explicit,PlaneRay.absolute,PlaneRay.V,Function.comp_apply]
  let L := K.map (fun T=>T (planeTest ψ))
  haveI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ (measurable_distOn_apply _)
  have hGivenN := center_given_coarsen L hGY hC hN hLaw
  have hY : J.map Y=volume := by
    change J.map ((fun g : PlaneField=>g (planeTest ψ))∘Prod.snd)=_
    rw [←Measure.map_map (measurable_distOn_apply _) measurable_snd,hField]
    exact unpinned_mass_one hh ((mass_planeTest ψ).trans hψ1)
  exact center_intensity_of_gaussian ((measurable_centerValue p s).comp measurable_fst)
    ((measurable_distOn_apply _).comp measurable_snd) (ne_of_gt (Real.toNNReal_pos.2 hvar)) hGivenN hY

theorem joint_eq_window {Y : Window} {R : Type} [MeasurableSpace R]
    {J J' : Measure (R×Fld Y)} [SigmaFinite (J.map Prod.fst)]
    (hRay : J.map Prod.fst=J'.map Prod.fst)
    (hChar : ∀ c : CoordJ,∀ B : Set R,MeasurableSet B→J (Prod.fst ⁻¹' B)≠∞→
        ∫ x in Prod.fst ⁻¹' B,cis (x.2 (comb Y c))∂J=
          ∫ x in Prod.fst ⁻¹' B,cis (x.2 (comb Y c))∂J') :
    J=J' := by
  have hField (B : Set R) (hB : MeasurableSet B) (hBf : J (Prod.fst ⁻¹' B)≠∞) :
      (J.restrict (Prod.fst ⁻¹' B)).map Prod.snd=
        (J'.restrict (Prod.fst ⁻¹' B)).map Prod.snd := by
    have hBf' : J' (Prod.fst ⁻¹' B)≠∞ := by
      rw [←Measure.map_apply measurable_fst hB,←hRay,Measure.map_apply measurable_fst hB]
      exact hBf
    let P := J.restrict (Prod.fst ⁻¹' B)
    let Q := J'.restrict (Prod.fst ⁻¹' B)
    haveI : IsFiniteMeasure P := isFiniteMeasure_restrict.2 hBf
    haveI : IsFiniteMeasure Q := isFiniteMeasure_restrict.2 hBf'
    change P.map Prod.snd=Q.map Prod.snd
    apply fld_measure_eq_of_comb_char
    intro c
    change (∫ y,(cis∘fun g : Fld Y=>g (comb Y c)) y∂P.map Prod.snd)=
      ∫ y,(cis∘fun g : Fld Y=>g (comb Y c)) y∂Q.map Prod.snd
    rw [integral_map measurable_snd.aemeasurable ((N21_2.continuous_cis.measurable.comp (measurable_distOn_apply (comb Y c))).aestronglyMeasurable),
      integral_map measurable_snd.aemeasurable ((N21_2.continuous_cis.measurable.comp (measurable_distOn_apply (comb Y c))).aestronglyMeasurable)]
    exact hChar c B hB hBf
  let ν := J.map (Prod.fst : R×Fld Y→R)
  let S (n : ℕ) := spanningSets ν n×ˢ(univ : Set (Fld Y))
  have hSU : ⋃ n,S n=univ := by
    rw [←iUnion_prod_const,iUnion_spanningSets,univ_prod_univ]
  have hSf (n : ℕ) : J (S n)≠∞ := by
    have he : S n=Prod.fst ⁻¹' spanningSets ν n := by ext x; simp [S]
    rw [he]
    rw [←Measure.map_apply measurable_fst (measurableSet_spanningSets ν n)]
    exact (measure_spanningSets_lt_top ν n).ne
  refine Measure.ext_of_generateFrom_of_iUnion _ S generateFrom_prod.symm isPiSystem_prod hSU ?_ hSf ?_
  · intro n
    refine ⟨spanningSets ν n,measurableSet_spanningSets ν n,univ,?_,rfl⟩
    change MeasurableSet (univ : Set (Fld Y))
    exact MeasurableSet.univ
  · rintro _ ⟨A,hA,B,hB,rfl⟩
    change MeasurableSet A at hA
    change MeasurableSet B at hB
    change J (A×ˢB)=J' (A×ˢB)
    -- Infinite ray rectangles follow by exhausting their first factor.
    let A₀ (n : ℕ) := A∩spanningSets ν n
    have hm (n : ℕ) : MeasurableSet (A₀ n) := hA.inter (measurableSet_spanningSets ν n)
    have hmono : Monotone A₀ := fun n m hnm=>inter_subset_inter_right _ (monotone_spanningSets ν hnm)
    have hU : ⋃ n,A₀ n=A := by simp [A₀,←inter_iUnion,iUnion_spanningSets]
    have hEq (n : ℕ) : J (A₀ n×ˢB)=J' (A₀ n×ˢB) := by
      have hfin : J (Prod.fst ⁻¹' A₀ n)≠∞ := by
        rw [←Measure.map_apply measurable_fst (hm n)]
        exact (measure_mono (inter_subset_right : A₀ n⊆spanningSets ν n)).trans_lt (measure_spanningSets_lt_top ν n) |>.ne
      have hh := congrArg (fun m : Measure (Fld Y)=>m B) (hField (A₀ n) (hm n) hfin)
      rw [Measure.map_apply measurable_snd hB,Measure.map_apply measurable_snd hB,
        Measure.restrict_apply (measurable_snd hB),Measure.restrict_apply (measurable_snd hB)] at hh
      have he : Prod.snd ⁻¹' B ∩ Prod.fst ⁻¹' A₀ n=A₀ n×ˢB := by ext x; simp [and_comm]
      rwa [he] at hh
    have hMon : Monotone (fun n=>A₀ n×ˢB) := fun n m hnm=>Set.prod_mono (hmono hnm) Subset.rfl
    rw [←hU,iUnion_prod_const,hMon.measure_iUnion,hMon.measure_iUnion]
    simp_rw [hEq]

theorem uniqueExt : UniqueExt := by
  intro Ω _ P _ h hh p hp U V hV Θ hΘR J J' hJ hJ' hField hField' Y hYΘ hY0
  obtain ⟨R,hR⟩ := hΘR
  obtain ⟨B,δ,base,a,f,g,hB,hRB,hVB,hδ,hδB,ha0,ha,has,har,hfr,hgi,hMoment,_,hvar,hEarly⟩ :=
    early_cuts_ext hV 0 R
  haveI : Fact (∀ z : ℂ,B<‖z‖→z∈Θ) := ⟨fun z hz=>hR (hRB.trans_lt hz)⟩
  have hr : 0<B⁻¹ := inv_pos.2 hB
  have hs (s : ℝ) (h : s≤base) : ∀ᵐ x∂J,s≤x.1.exitTime V :=
    hJ.2.1.mono fun x hx=>h.trans (hEarly x.1 hx.1 hx.2.1)
  have hs' (s : ℝ) (h : s≤base) : ∀ᵐ x∂J',s≤x.1.exitTime V :=
    hJ'.2.1.mono fun x hx=>h.trans (hEarly x.1 hx.1 hx.2.1)
  have hv (s : ℝ) (h : s≤base) : 0<greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-s := by linarith
  have hCenter (s : ℝ) (h : s≤base) := center_marginal_ext hh.measurable hJ hField hV.1 hB hVB
    hr le_rfl hδ hδB a ha0 ha has har (hs s h) (hv s h)
  have hCenter' (s : ℝ) (h : s≤base) := center_marginal_ext hh.measurable hJ' hField' hV.1 hB hVB
    hr le_rfl hδ hδB a ha0 ha has har (hs' s h) (hv s h)
  obtain ⟨Wm,hW,hBW,hW0⟩ := exists_wiener
  letI := hW
  let ν := Wm.prod Wm
  have hν (n : ℕ) : IsBrownianReal (entranceIncrement bilateralNoise n) ν :=
    isBrownianReal_entranceIncrement hBW.toIsPreBrownianReal n
  obtain ⟨hRay,X,hPre,hGap⟩ := absolute_ray_uniqueness hp hJ hJ' hs hs' hCenter hCenter'
    hV.1 hB hVB hδ hδB a f g ha0 ha has har hfr hgi hMoment.ne' hvar.le hν hBW hW0
  have hRayCenter : (J.map Prod.fst).map (fun e=>centerValue e p base)=volume := by
    rw [Measure.map_map (measurable_centerValue p base) measurable_fst]
    exact hCenter base le_rfl
  haveI : SigmaFinite (J.map Prod.fst) := by
    apply SigmaFinite.of_map _ (measurable_centerValue p base).aemeasurable
    rw [hRayCenter]
    infer_instance
  let G : PlaneRay×PlaneField→PlaneRay×Fld Y := fun z=>(z.1,restrictDist Y z.2)
  have hG : Measurable G := measurable_fst.prodMk ((measurable_restrictDist Y).comp measurable_snd)
  have hfst (μ : Measure (PlaneRay×PlaneField)) : (μ.map G).map Prod.fst=μ.map Prod.fst := by
    rw [Measure.map_map measurable_fst hG]
    rfl
  haveI : SigmaFinite ((J.map G).map Prod.fst) := by rw [hfst];infer_instance
  change J.map G=J'.map G
  apply joint_eq_window
  · rw [hfst,hfst]
    exact hRay
  intro c S hS hSf
  have hYtop : Y≤(⊤:Window) := le_top
  let φ : PlaneTest := testIncl Y (⊤:Window) (comb Y c)
  have hφc : (φ:ℂ→ℝ)=comb Y c := coe_testIncl hYtop _
  have hφY : tsupport φ⊆points Y := by
    rw [hφc]
    exact (comb Y c).tsupport_subset
  have hφΘ : tsupport φ⊆Θ := hφY.trans hYΘ
  have hφ0 : (0:ℂ)∉tsupport φ := fun h=>hY0 (hφY h)
  have hPre' : J.map Prod.fst (S)≠∞ := by
    rw [←hfst,Measure.map_apply measurable_fst hS]
    exact hSf
  have hSJ : J (Prod.fst ⁻¹' S)≠∞ := by rwa [Measure.map_apply measurable_fst hS] at hPre'
  obtain ⟨s,hsbase,hSupport⟩ := exists_early_test_cut hV.1 φ hφ0 base
  have hSup : ∀ᵐ x∂J,tsupport φ⊆x.1.outside s :=
    hJ.2.1.mono fun x hx=>(hSupport x.1 hx.1 hx.2.1).2
  have hAll : ∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂J=∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂J' := by
    refine slab_char_exhaustion hRay ((measurable_centerValue p s).comp measurable_fst) φ (fun n=>?_) S hS hSJ
    exact absolute_slab_char_comparison hh hp hJ hJ' hField hField' hRay
      (hs s hsbase.le) (hs' s hsbase.le) (hCenter s hsbase.le) (hCenter' s hsbase.le)
      hV.1 hB hVB hr le_rfl hδ hδB a ha0 ha has har (hv s hsbase.le).le hν hPre (hGap s hsbase.le)
      φ hφΘ hSup (show -(n+1:ℝ)<n+1 by linarith [show (0:ℝ)≤(n:ℝ) by positivity])
  have hco (μ : Measure (PlaneRay×PlaneField)) :
      ∫ x in Prod.fst ⁻¹' S,cis (x.2 (comb Y c))∂μ.map G=∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂μ := by
    have hm : Measurable (fun x : PlaneRay×Fld Y=>cis (x.2 (comb Y c))) :=
      N21_2.continuous_cis.measurable.comp ((measurable_distOn_apply _).comp measurable_snd)
    rw [setIntegral_map (measurable_fst hS) hm.aestronglyMeasurable hG.aemeasurable]
    rfl
  rw [hco,hco]
  exact hAll

end IGBlueprint.Lib.N22_1.Ext

end

namespace IGBlueprint.Lib.N22_1.Ext

open LQGMetric InteractingSLE.GFF

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 N21_1Pair Complex

open IGBlueprint.Root80_5

theorem continuous_exterior {p : Seed} {U V : Window} {m : ℂ→ℝ} {J : Measure (ExitPair U)}
    (hJ : ExteriorPrescription p m V J) : ∀ᵐ x∂J,x.1∈planeCont := by
  filter_upwards [hJ.2.1] with x hx
  exact continuous_stopped_plane hx.1 hx.2.1

/-- Off a compact set with connected complement one is in the exterior of every trace inside it. -/
theorem compl_subset_exterior {K : Set ℂ} (hK : IsCompact K) (hc : IsPreconnected Kᶜ)
    {e : PlaneRay} {s : ℝ} (h : e.trace s⊆K) : Kᶜ⊆e.exterior s := by
  intro z hz
  change pt z∈unboundedComp (e.trace s)
  have hinf : pole∈closure (pt '' Kᶜ) := by
    have ht : Tendsto (fun w : ℂ=>pt w) (cocompact ℂ) (𝓝 pole) := by
      have := (OnePoint.tendsto_coe_infty (X:=ℂ))
      rw [coclosedCompact_eq_cocompact] at this
      exact this
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [hK.compl_mem_cocompact] with w hw
    exact ⟨w,hw,rfl⟩
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hs : IsPreconnected (insert pole (pt '' Kᶜ)) :=
    (hc.image pt hpt.continuousOn).subset_closure (subset_insert _ _) (insert_subset hinf subset_closure)
  have hsub : insert pole (pt '' Kᶜ)⊆(pt '' e.trace s)ᶜ := by
    rintro w (rfl|⟨v,hv,rfl⟩) ⟨u,hu,hq⟩
    · exact OnePoint.coe_ne_infty _ hq
    · have huv : u=v := OnePoint.coe_injective hq
      exact hv (h (huv ▸ hu))
  exact hs.subset_connectedComponentIn (mem_insert _ _) hsub (mem_insert_of_mem _ ⟨z,hz,rfl⟩)

def offK {K : Set ℂ} (hK : IsCompact K) : Window := ⟨Kᶜ,hK.isClosed.isOpen_compl⟩

end IGBlueprint.Lib.N22_1.Ext

end
