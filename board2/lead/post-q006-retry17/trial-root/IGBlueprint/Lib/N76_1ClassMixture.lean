import IGBlueprint.Lib.N76_1MixtureTest
import IGBlueprint.Lib.N76_1AverageIdentification
import IGBlueprint.Lib.N76_1CommonReadings
import IGBlueprint.Lib.N76_1TargetContinuity
import IGBlueprint.Lib.N76_1BumpScale
import IGBlueprint.Lib.N76_1ChartIndex
import IGBlueprint.Lib.N76_1CirclePatch

/-! A smooth pushed source density is the mixture of the corresponding
actual analytic image circles. On the common certificate its literal
distribution pairing equals the average of their zero-width readings. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory TopologicalSpace QuantumZipper
open scoped Distributions Classical ENNReal

namespace IGBlueprint.Lib.N76_1ClassMixture

open N76_1CircleIndex N76_1ZeroWidth N76_1CommonReadings N76_1ChartIndex N76_1TargetBuffer N76_1TargetSmooth
  N76_1TargetContinuity N76_1TestContinuity N76_1BumpScale N76_1TargetDensity N76_1MixtureTest
  N76_1AverageIdentification N76_1CircleRead N76_1MollifierMass

/-- The original angle probability on the compact unit circle subtype. -/
def angleMeasure : Measure UnitCircle := (circleUnif 0 1).comap Subtype.val

theorem angleMeasure_map : angleMeasure.map (Subtype.val : UnitCircle→ℂ)=circleUnif 0 1 := by
  unfold angleMeasure
  rw [Measure.map_comap_subtype_coe isClosed_sphere.measurableSet,Measure.restrict_eq_self_of_ae_mem]
  filter_upwards [show ∀ᵐ u∂circleUnif 0 1,‖u‖=1 by simpa using CircleMV.ae_circleUnif 0 1] with u hu
  simpa [mem_sphere,dist_zero_right] using hu

instance angleMeasure_probability : IsProbabilityMeasure angleMeasure :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1 (by rw [angleMeasure_map];infer_instance)

/-- A curve's subtype probability and the Borel extension used by the
analytic certificate give the identical image measure. -/
theorem angle_curve_law (c : CurveIndex) (s : ℝ) :
    angleMeasure.map c=(circleUnif 0 1).map (circleEval (c,s)) := by
  rw [←angleMeasure_map,Measure.map_map (measurable_circleEval (c,s)) measurable_subtype_coe]
  congr 1
  funext u
  exact (circleEval_coe (c,s) u).symm

/-- All positive smoothing widths in a given analytic class use this
single compact target support. -/
def classCompact (U : Window) (p : Parameters) : Compacts ℂ :=
  ⟨(fun xy : ℂ × ℂ=>xy.1+xy.2) '' (buffer U (imageBound p) (bufferWidth p)×ˢclosedBall 0 (bufferWidth p)),
    ((isCompact_buffer U (imageBound p) (bufferWidth p)).prod (isCompact_closedBall _ _)).image (continuous_fst.add continuous_snd)⟩

theorem classCompact_subset (U : Window) (p : Parameters) : (classCompact U p:Set ℂ)⊆points U :=
  buffer_sum_inside U _ (by unfold bufferWidth;positivity) le_rfl

/-- Positive target smoothing with a supported image law is a literal
smooth function on the fixed compact support. -/
def classTest {U : Window} {p : Parameters} {s : ℝ} (hs : 0 < s) (hsa : s≤bufferWidth p)
    (law : Measure ℂ) [IsProbabilityMeasure law]
    (hλ : ∀ᵐ w∂law,w∈buffer U (imageBound p) (bufferWidth p)) : 𝓓^{⊤}_{classCompact U p}(ℂ,ℝ) :=
  ⟨targetKernel s law,targetKernel_smooth hs law,by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro h
    obtain ⟨xy,hxy,rfl⟩ := support_buffer hs (isCompact_buffer U _ _) hλ h
    exact hz ⟨xy,⟨hxy.1,closedBall_subset_closedBall hsa hxy.2⟩,rfl⟩⟩

/-- On a positive-width class, the smoothed test itself is jointly
continuous in the compact-support test topology as the curve varies. -/
theorem continuous_classTest {A : Type*} [TopologicalSpace A] {U : Window} {p : Parameters}
    {s : ℝ} (hs : 0 < s) (hsa : s≤bufferWidth p) (c : A→CurveIndex) (hc : Continuous c)
    (hbuffer : ∀ a u,c a u∈buffer U (imageBound p) (bufferWidth p)) :
    Continuous (fun a=>classTest hs hsa (angleMeasure.map (c a))
      ((ae_map_iff (c a).continuous.measurable.aemeasurable (isCompact_buffer U _ _).isClosed.measurableSet).2
        (ae_of_all _ (hbuffer a)))) := by
  apply continuous_iff_continuousAt.2
  intro a
  obtain ⟨R,hR⟩ := (classCompact U p).isCompact.isBounded.subset_closedBall (0:ℂ)
  have hMb (b : A) : ∀ᵐ u∂angleMeasure,‖c b u‖≤(imageBound p:ℝ) :=
    ae_of_all _ fun u=>by simpa [mem_closedBall,dist_zero_right] using (hbuffer b u).1
  have hclose : ∀ ε : ℝ,0<ε→∀ᶠ b in 𝓝 a,∀ᵐ u∂angleMeasure,dist (c b u) (c a u)≤ε := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 (hc.tendsto a) ε hε] with b hb
    exact ae_of_all _ fun u=>(BoundedContinuousFunction.dist_coe_le_dist (f:=c b) (g:=c a) u).trans hb.le
  apply tendsto_test_of_uniform_jets
  intro i ε hε
  filter_upwards [uniform_target_jet angleMeasure (fun b u=>c b u) (c a)
    (fun b=>(c b).continuous.measurable) (c a).continuous.measurable hs
    (tendsto_const_nhds : Tendsto (fun _ : A=>s) (𝓝 a) (𝓝 s)) hMb (hMb a) hclose i hε (R:=R)] with b hb
  intro z hz
  exact hb z (hR hz)

/-- The smoothing convolution may be read as convolution of the original
smooth density with the bump probability itself. -/
theorem density_convolution {K : Compacts ℂ} (φ : 𝓓^{⊤}_{K}(ℂ,ℝ))
    (hφ : ∀ w,0≤φ w) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    targetKernel s (weight volume φ) z=∫ y,φ (z-y)∂weight volume (scaledBump s) := by
  unfold targetKernel weight
  rw [GoodSample.integral_withDensity_ofReal φ.continuous.measurable hφ,
    GoodSample.integral_withDensity_ofReal (scaledBump_smooth s).continuous.measurable (scaledBump_nonneg hs)]
  rw [←integral_sub_left_eq_self (fun w=>φ w*scaledBump s (z-w)) volume z]
  apply integral_congr
  intro w
  rw [sub_sub_cancel,mul_comm]

/-- The actual original compact density is the mixture of the curves in
the analytic class. Hence its literal pairing is the average of their
canonical zero-width values, with no exceptional set depending on the
chosen compact family or the sample-selected chart. -/
theorem actual_class_mixture {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {U : Window} {g : Fld U} (hg : Common U g) (p : Parameters) (n : ℕ)
    (c : A→CurveIndex) (hc : Continuous c)
    (hclass : ∀ a,(c a,bufferWidth p)∈analyticClass U p n)
    (φ : 𝓓^{⊤}_{classCompact U p}(ℂ,ℝ)) (hφ0 : ∀ z,0≤φ z)
    (hlaw : (μ.prod angleMeasure).map (fun x : A×UnitCircle=>c x.1 x.2)=weight volume φ) :
    g (TestFunction.ofSupportedIn (classCompact_subset U p) φ)=∫ a,rawRead g (c a)∂μ := by
  have ha : 0<bufferWidth p := by unfold bufferWidth;positivity
  let K := classCompact U p
  have hK : (K:Set ℂ)⊆points U := classCompact_subset U p
  let M (x : A×UnitCircle) := c x.1 x.2
  have hMm : Measurable M := (continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd)).measurable
  have hbuffer (a : A) (u : UnitCircle) := (hclass a).2.1 u
  have hma (a : A) : ∀ᵐ w∂angleMeasure.map (c a),w∈buffer U (imageBound p) (bufferWidth p) :=
    (ae_map_iff (c a).continuous.measurable.aemeasurable (isCompact_buffer U _ _).isClosed.measurableSet).2 (ae_of_all _ (hbuffer a))
  have hmAll : ∀ᵐ w∂(μ.prod angleMeasure).map M,w∈buffer U (imageBound p) (bufferWidth p) :=
    (ae_map_iff hMm.aemeasurable (isCompact_buffer U _ _).isClosed.measurableSet).2 (ae_of_all _ fun x=>hbuffer x.1 x.2)
  let s (l : ℕ) := min (bufferWidth p) ((l:ℝ)+1)⁻¹
  have hs (l : ℕ) : 0 < s l := lt_min ha (by positivity)
  have hsa (l : ℕ) : s l≤bufferWidth p := min_le_left _ _
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>bufferWidth p) atTop (𝓝 (bufferWidth p))).min N76_1CirclePatch.scales_limit
    simpa [s,min_eq_right ha.le] using h
  let ν (l : ℕ) := weight volume (scaledBump (s l))
  letI (l : ℕ) : IsProbabilityMeasure (ν l) := bump_probability (hs l)
  have hν (l : ℕ) : ∀ᵐ y∂ν l,‖y‖ ≤ s l := by
    rw [show ν l=(weight volume (scaledBump 1)).map (fun z : ℂ=>s l • z) from (bump_scale_law (hs l)).symm]
    apply (ae_map_iff (measurable_const_smul (s l)).aemeasurable (isClosed_le continuous_norm continuous_const).measurableSet).2
    filter_upwards [unit_bump_ae] with z hz
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hs l)]
    exact mul_le_of_le_one_right (hs l).le hz
  let ψ (l : ℕ) := classTest (hs l) (hsa l) ((μ.prod angleMeasure).map M) hmAll
  let P (l : ℕ) (a : A) := classTest (hs l) (hsa l) (angleMeasure.map (c a)) (hma a)
  have hPc (l : ℕ) : Continuous (P l) := continuous_classTest (hs l) (hsa l) c hc hbuffer
  have hψ (l : ℕ) (z : ℂ) : ψ l z=∫ y,φ (z-y)∂ν l := by
    change targetKernel (s l) ((μ.prod angleMeasure).map M) z=_
    rw [hlaw]
    exact density_convolution φ hφ0 (hs l) z
  have hjet (l i : ℕ) := mixture_jets μ angleMeasure (hs l) M hMm (P l) (hPc l) (ψ l)
    (fun a z=>rfl) (fun z=>rfl) i
  obtain ⟨C,hC,hall⟩ := hg p
  obtain ⟨G,hG,he,hmod⟩ := hall n
  let Q (a : A) : closure (analyticClass U p n) := ⟨(c a,0),zero_mem_closure ha (hclass a)⟩
  have hQc : Continuous Q := (hc.prodMk continuous_const).subtype_mk _
  have hread (a : A) : rawRead g (c a)=G (Q a) := rawRead_eq_extension ha g G hG.continuous he (hclass a)
  have hreadc : Continuous (fun a=>rawRead g (c a)) := (hG.continuous.comp hQc).congr fun a=>(hread a).symm
  have heq (l : ℕ) (a : A) : g (TestFunction.ofSupportedIn hK (P l a))=smoothRead g (c a) (s l) := by
    rw [smoothRead_eq ha g (good_rescale (hclass a) (hs l) (hsa l))]
    congr 1
    ext z
    change targetKernel (s l) (angleMeasure.map (c a)) z=targetKernel (s l) ((circleUnif 0 1).map (circleEval (c a,s l))) z
    rw [angle_curve_law]
  have hlim : ∀ ε>0,∀ᶠ l in atTop,∀ a,dist (g (TestFunction.ofSupportedIn hK (P l a))) (rawRead g (c a))≤ε := by
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := uniform_reading_limit ha g G hG he ε hε
    filter_upwards [hs0.eventually (Iio_mem_nhds hδ)] with l hl
    intro a
    rw [heq]
    exact (hd _ _ (good_rescale (hclass a) (hs l) (hsa l)) hl).le
  exact identify_average hK g μ φ ψ ν hs0 hν hψ P hPc hjet _ hreadc hlim

end IGBlueprint.Lib.N76_1ClassMixture

#print axioms IGBlueprint.Lib.N76_1ClassMixture.angleMeasure
#print axioms IGBlueprint.Lib.N76_1ClassMixture.angleMeasure_map
#print axioms IGBlueprint.Lib.N76_1ClassMixture.angleMeasure_probability
#print axioms IGBlueprint.Lib.N76_1ClassMixture.angle_curve_law
#print axioms IGBlueprint.Lib.N76_1ClassMixture.classCompact
#print axioms IGBlueprint.Lib.N76_1ClassMixture.classCompact_subset
#print axioms IGBlueprint.Lib.N76_1ClassMixture.classTest
#print axioms IGBlueprint.Lib.N76_1ClassMixture.continuous_classTest
#print axioms IGBlueprint.Lib.N76_1ClassMixture.density_convolution
#print axioms IGBlueprint.Lib.N76_1ClassMixture.actual_class_mixture
