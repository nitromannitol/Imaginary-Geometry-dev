import IGBlueprint.Lib.N76_1ChartLocal
import IGBlueprint.Lib.N76_1SourceMixture
import IGBlueprint.Lib.N76_1ActualDiffLaw
import IGBlueprint.Lib.N42_1HarmonicTransfer
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Identify the literal pushed source circle test with the average of
actual raw target curve values on the common analytic-class event.
The bump variable and uniform source angle retain their exact laws. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory TopologicalSpace QuantumZipper
open scoped ENNReal Distributions Classical

namespace IGBlueprint.Lib.N76_1PushedClass
open N76_1CircleRead N76_1CirclePatch N76_1CommonReadings N76_1ChartIndex N76_1ZeroWidth
open N76_1ChartLocal N76_1ClassMixture N76_1SourceMixture N76_1ActualDiffLaw
open N76_1CoupledProbe N76_1TargetDensity N76_1TargetSmooth N76_1BumpScale
open N4_6FieldCompose

abbrev BumpBall := ↥(closedBall (0:ℂ) 1)

def bumpMeasure : Measure BumpBall := (weight volume (scaledBump 1)).comap Subtype.val

instance compact_bumpBall : CompactSpace BumpBall := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
instance nonempty_bumpBall : Nonempty BumpBall := ⟨⟨0,mem_closedBall_self zero_le_one⟩⟩

theorem bumpMeasure_map : bumpMeasure.map (Subtype.val : BumpBall→ℂ)=weight volume (scaledBump 1) := by
  rw [bumpMeasure,Measure.map_comap_subtype_coe isClosed_closedBall.measurableSet]
  apply Measure.restrict_eq_self_of_ae_mem
  exact unit_bump_ae.mono fun x hx=>by simpa [mem_closedBall,dist_zero_right] using hx

instance bumpMeasure_probability : IsProbabilityMeasure bumpMeasure := by
  haveI : IsProbabilityMeasure (weight volume (scaledBump 1)) := bump_probability one_pos
  apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1
  rw [bumpMeasure_map]
  infer_instance

/-- The compact parameter law maps to the original independent source
bump and circle angle law. -/
theorem compact_parameter_law : (bumpMeasure.prod angleMeasure).map
    (fun p : BumpBall×UnitCircle=>(p.1.val,p.2.val))=base := by
  rw [show (fun p : BumpBall×UnitCircle=>(p.1.val,p.2.val))=Prod.map Subtype.val Subtype.val from rfl,
    Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,bumpMeasure_map,angleMeasure_map]
  rfl

/-- Exact raw read of the original (unpadded) smooth source test, after
transporting its entire density by the actual conformal chart. -/
theorem pushed_class_pairing {U V : Window} {g : Fld U} (hg : Common U g)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) {b : ℂ→ℝ} (hb : ContinuousOn b (points V))
    {z : ℂ} {r : ℝ} (hr : 0<r) (hB : closedBall z (4*r)⊆points V)
    (p : Parameters)
    (hBuf : MapsTo F (closedBall z (r+r/4)) (buffer U (imageBound p) (bufferWidth p)))
    (hClass : ∀ w∈closedBall z (r/4), (chartAt hF (w,r),bufferWidth p)∈analyticClass U p 0)
    (n : ℕ) (ht : ((n:ℝ)+1)⁻¹≤r/4) :
    pullAdd V F b g (circleTest (U:=V) z r n) =
      (∫ u,rawRead g (chartAt hF (z+((n:ℝ)+1)⁻¹ • (u:BumpBall).val,r))∂bumpMeasure)+
      ∫ y,b y*circleTest (U:=V) z r n y := by
  let t : ℝ := ((n:ℝ)+1)⁻¹
  have ht0 : 0<t := by unfold t;positivity
  let φ := circleTest (U:=V) z r n
  have hBall : closedBall z (r+t)⊆points V := (closedBall_subset_closedBall (by linarith)).trans hB
  have hφ : ∀ w,φ w=circleKernel t (z,r) w := circleTest_apply z hr n hBall
  have hφS : tsupport (φ:ℂ→ℝ)⊆closedBall z (r+t) := by
    rw [show (φ:ℂ→ℝ)=circleKernel t (z,r) from funext hφ]
    simpa only [abs_of_pos hr] using circleKernel_support ht0 (z,r)
  obtain ⟨P,hPs,hP,hPi,hPj⟩ := pullAdd_rule hF hi hm hb
  let ψ := P φ
  have hψ0 : ∀ y,0≤ψ y := by
    intro y
    by_cases hy : y∈F '' points V
    · obtain ⟨w,hw,rfl⟩ := hy
      have hnon : 0≤φ w := by rw [hφ,←literal_kernel t z r];exact targetKernel_nonneg ht0 _ _
      have hd := pow_pos (norm_pos_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hF hi hw)) 2
      exact nonneg_of_mul_nonneg_right (hPj φ w hw ▸ hnon) hd
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hy (hPs φ h))]
  have hψS : tsupport (ψ:ℂ→ℝ)⊆(classCompact U p:Set ℂ) := by
    intro y hy
    obtain ⟨w,hw,rfl⟩ := N42_1HarmonicTransfer.push_support hF hi P hPs hPj φ hy
    have hb := hBuf (closedBall_subset_closedBall (by linarith : r+t≤r+r/4) (hφS hw))
    exact ⟨(F w,0),⟨hb,mem_closedBall_self (by unfold bufferWidth;positivity)⟩,add_zero _⟩
  let Ψ : 𝓓^{⊤}_{classCompact U p}(ℂ,ℝ) := ⟨ψ,ψ.contDiff,fun y hy=>image_eq_zero_of_notMem_tsupport (fun h=>hy (hψS h))⟩
  let c (u : BumpBall) := chartAt hF (z+t • u.val,r)
  have hcLoc (u : BumpBall) : z+t • u.val∈closedBall z (r/4) := by
    have hu : ‖u.val‖≤1 := by simpa [mem_closedBall,dist_zero_right] using u.property
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht0]
    exact (mul_le_of_le_one_right ht0.le hu).trans ht
  have hc : Continuous c := (continuous_local_index hF hr hB).comp_continuous
    (by fun_prop : Continuous (fun u : BumpBall=>(z+t • u.val,r)))
    (fun u=>⟨hcLoc u,by constructor <;> linarith⟩)
  have hMeet (u : BumpBall) : (c u,bufferWidth p)∈analyticClass U p 0 := hClass _ (hcLoc u)
  have hSource (u : BumpBall) (v : UnitCircle) : z+t • u.val+r • v.val∈closedBall z (r+t) := by
    have hu : ‖u.val‖≤1 := by simpa [mem_closedBall,dist_zero_right] using u.property
    have hv : ‖v.val‖=1 := by simpa [mem_sphere,dist_zero_right] using v.property
    rw [mem_closedBall,dist_eq_norm,show z+t • u.val+r • v.val-z=t • u.val+r • v.val by abel]
    exact (norm_add_le _ _).trans (by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht0,abs_of_pos hr,hv,mul_one];nlinarith)
  have hCurve (u : BumpBall) (v : UnitCircle) : c u v=F (z+t • u.val+r • v.val) := by
    have hb' : closedBall (z+t • u.val) r⊆points V := by
      intro y hy
      apply hBall
      exact (dist_triangle y (z+t • u.val) z).trans (by
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht0]
        have hu : ‖u.val‖≤1 := by simpa [mem_closedBall,dist_zero_right] using u.property
        linarith [mem_closedBall.1 hy,mul_le_of_le_one_right ht0.le hu])
    rw [show c u=chartAt hF (z+t • u.val,r) from rfl,chartAt_eq hF hr hb']
    rfl
  let F₀ := (points V).piecewise F (fun _=>0)
  have hF₀ : Measurable F₀ := hF.continuousOn.measurable_piecewise continuousOn_const V.isOpen.measurableSet
  have hPush (a : ℂ→ℝ) : (∫ w,a w*ψ w)=∫ w,a (F₀ w)*φ w := by
    rw [hPi]
    apply integral_congr
    intro w
    by_cases hw : w∈points V
    · rw [show F₀ w=F w from piecewise_eq_of_mem _ _ _ hw]
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hw (φ.tsupport_subset h)),mul_zero,mul_zero]
  let M (u : BumpBall×UnitCircle) := c u.1 u.2
  have hMm : Measurable M := (continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd)).measurable
  have hLaw : (bumpMeasure.prod angleMeasure).map M=weight volume ψ := by
    haveI : IsFiniteMeasure (weight volume ψ) := (QuantumZipper.isGoodMeas_withDensity ψ.continuous ψ.hasCompactSupport).1
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro a
    obtain ⟨C,hC⟩ := a.hasCompactSupport.exists_bound_of_continuous a.continuous
    have he : (M : BumpBall×UnitCircle→ℂ)=
        (fun p : ℂ × ℂ=>F₀ (z+t • p.1+r • p.2))∘(fun p : BumpBall×UnitCircle=>(p.1.val,p.2.val)) := by
      funext p
      rw [show M p=c p.1 p.2 from rfl,hCurve]
      exact (piecewise_eq_of_mem _ _ _ (hBall (hSource p.1 p.2))).symm
    have hFmap : Measurable (fun p : ℂ × ℂ=>F₀ (z+t • p.1+r • p.2)) := hF₀.comp (by fun_prop)
    rw [he,←Measure.map_map hFmap (by fun_prop),compact_parameter_law]
    rw [integral_map hFmap.aemeasurable a.continuous.aestronglyMeasurable]
    have hAvg := pushed_average hF₀ ht0 z r φ ψ hφ hPush a a.continuous.measurable hC
    have hi : Integrable (fun p : ℂ × ℂ=>a (F₀ (z+t • p.1+r • p.2))) base := by
      letI := base_probability
      exact Integrable.of_bound (a.continuous.measurable.comp hFmap).aestronglyMeasurable C (ae_of_all _ fun _=>hC _)
    rw [integral_prod _ hi,←hAvg]
    unfold weight
    rw [GoodSample.integral_withDensity_ofReal ψ.continuous.measurable hψ0]
    congr 1
    funext w
    ring
  have hRead := actual_class_mixture bumpMeasure hg p 0 c hc hMeet Ψ hψ0 hLaw
  have hψ' : TestFunction.ofSupportedIn (classCompact_subset U p) Ψ=ψ := by ext w;rfl
  rw [hψ'] at hRead
  rw [hP,hRead]

end IGBlueprint.Lib.N76_1PushedClass

#print axioms IGBlueprint.Lib.N76_1PushedClass.bumpMeasure_map
#print axioms IGBlueprint.Lib.N76_1PushedClass.compact_parameter_law
#print axioms IGBlueprint.Lib.N76_1PushedClass.pushed_class_pairing
