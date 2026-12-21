import IGBlueprint.Lib.N22_1AbsoluteCenterEvalData
import IGBlueprint.Lib.N22_1StoppedTraceBound
import IGBlueprint.Lib.N22_1SlabAllTests
import IGBlueprint.Lib.N22_1CenterIntegrability
import IGBlueprint.Lib.N22_1CanonicalMarkedClock
import IGBlueprint.Lib.GivenOutput

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

/-- On a finite slab the conditional center data and integrability
of every compact plane evaluation follow from the actual Gaussian law. -/
theorem slab_mean_process_data {Ω : Type} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P₀)
    {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J)
    (hField : J.map Prod.snd=(P₀.prod volume).map (model 1 h))
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B r δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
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
      (∀ t φ,∀ᵐ x∂P,(K t (A t x.1)).map (fun g=>g φ)=
        gaussianReal (M t (A t x.1) φ) (greenCov (x.1.outside (min (s+t) (x.1.exitTime V))) φ φ).toNNReal) ∧
      (∀ t,∀ᵐ x∂P,Represents (M t (A t x.1)) (x.1.outside (min (s+t) (x.1.exitTime V)))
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
    exact absolute_center_eval_data hg hm.2 hB hr hrB hδ hδr
      ((stopped_capacity_upper hV hx.1 hx.2.1 hB hVB).2 _ hu) ψ hψ0 hψ1 hsupp hrad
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
    filter_upwards [hData 0,hChar 0 α,hPac.ae_le hs] with x hd hc hsx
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
    exact mul_le_mul_left' (Measure.restrict_le_self S) _
  exact slab_all_tests_integrable hh hField hc hDom (mass_planeTest ψ |>.trans hψ1) hY

end IGBlueprint.Lib.N22_1
