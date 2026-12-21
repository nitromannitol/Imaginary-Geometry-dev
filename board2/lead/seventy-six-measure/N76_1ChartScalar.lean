import IGBlueprint.Lib.N76_1PushedClass

/-! The literal source regularization converges, on the common original
field event, to the raw image-circle value plus the actual continuous
additive circle mean. Both are continuous in the small-radius chart
region, and the chosen scalar limit equals this value there. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory QuantumZipper
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N76_1ChartScalar
open N76_1CircleRead N76_1CirclePatch N76_1CommonReadings N76_1ChartLocal
open N76_1ClassMixture N76_1PushedClass N76_1ZeroWidth N76_1ChartIndex N76_1ActualDiffLaw
open N76_1SourceMixture N76_1CoupledProbe N76_1TargetDensity

def circleAddition (b : ℂ→ℝ) (q : ℂ×ℝ) : ℝ :=
  ∫ v : UnitCircle,b (q.1+q.2 • v.val)∂angleMeasure

/-- Uniform deterministic estimates for continuous functions on compact
parameter spaces pass through integration against a probability law. -/
theorem integral_close {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {f g : A→ℝ} (hf : Continuous f) (hg : Continuous g) {ε : ℝ}
    (h : ∀ a,‖f a-g a‖≤ε) : ‖(∫ a,f a∂μ)-(∫ a,g a∂μ)‖≤ε := by
  have hI (F : A→ℝ) (hc : Continuous F) : Integrable F μ := hc.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport F) (subset_univ _))
  rw [←integral_sub (hI f hf) (hI g hg)]
  simpa using norm_integral_le_of_norm_le_const (ae_of_all _ h)

/-- The exact added scalar is continuous at a buffered circle in the
source domain. -/
theorem continuousAt_addition {V : Window} {b : ℂ→ℝ} (hb : ContinuousOn b (points V))
    {z : ℂ} {r : ℝ} (hr : 0<r) (hB : closedBall z (4*r)⊆points V) :
    ContinuousAt (circleAddition b) (z,r) := by
  let K := closedBall z (4*r)
  have hUc := (isCompact_closedBall z (4*r)).uniformContinuousOn_of_continuous (hb.mono hB)
  apply Metric.continuousAt_iff.2
  intro ε hε
  obtain ⟨δ,hδ,hMod⟩ := Metric.uniformContinuousOn_iff.1 hUc (ε/2) (half_pos hε)
  refine ⟨min (r/4) (δ/2),lt_min (by positivity) (half_pos hδ),fun q hq=>?_⟩
  have hδ' := hq.trans_le (min_le_right _ _)
  have hr' := hq.trans_le (min_le_left _ _)
  have h₁ := (dist_fst_le q (z,r)).trans_lt hr'
  have h₂ := (dist_snd_le q (z,r)).trans_lt hr'
  rw [Real.dist_eq] at h₂
  have hs : 0<q.2 := by have := (abs_lt.1 h₂).1;linarith
  have hS (v : UnitCircle) : q.1+q.2 • v.val∈K := by
    have hv : ‖v.val‖=1 := by simpa [mem_sphere,dist_zero_right] using v.property
    change ‖q.1+q.2 • v.val-z‖≤4*r
    have h := norm_add_le (q.1-z) (q.2 • v.val)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,hv,mul_one] at h
    rw [show q.1+q.2 • v.val-z=(q.1-z)+q.2 • v.val by abel]
    rw [dist_eq_norm] at h₁
    exact h.trans (by linarith [(abs_lt.1 h₂).2])
  have hz (v : UnitCircle) : z+r • v.val∈K := by
    have hv : ‖v.val‖=1 := by simpa [mem_sphere,dist_zero_right] using v.property
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hv,mul_one]
    linarith
  have hfc : Continuous (fun v : UnitCircle=>b (q.1+q.2 • v.val)) :=
    continuousOn_univ.mp ((hb.mono hB).comp (by fun_prop) (fun v _=>hS v))
  have hgc : Continuous (fun v : UnitCircle=>b (z+r • v.val)) :=
    continuousOn_univ.mp ((hb.mono hB).comp (by fun_prop) (fun v _=>hz v))
  change dist (∫ v : UnitCircle,b (q.1+q.2 • v.val)∂angleMeasure) (∫ v : UnitCircle,b (z+r • v.val)∂angleMeasure)<ε
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (integral_close angleMeasure hfc hgc (ε:=ε/2) ?_) (half_lt_self hε)
  intro v
  rw [←dist_eq_norm]
  apply (hMod (hS v) (hz v) ?_).le
  have hv : ‖v.val‖=1 := by simpa [mem_sphere,dist_zero_right] using v.property
  rw [dist_eq_norm,show q.1+q.2 • v.val-(z+r • v.val)=(q.1-z)+(q.2-r) • v.val by rw [sub_smul];abel]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,Real.norm_eq_abs,hv,mul_one,←dist_eq_norm,←Real.dist_eq]
  linarith [dist_fst_le q (z,r),dist_snd_le q (z,r)]

/-- The actual integral of a continuous addition against the frozen
source test tends to the ordinary uniform circle mean. -/
theorem addition_limit {V : Window} {b : ℂ→ℝ} (hb : ContinuousOn b (points V))
    {z : ℂ} {r : ℝ} (hr : 0<r) (hB : closedBall z (4*r)⊆points V) :
    Tendsto (fun n=>∫ y,b y*circleTest (U:=V) z r n y) atTop (𝓝 (circleAddition b (z,r))) := by
  let K := closedBall z (4*r)
  let μ := bumpMeasure.prod angleMeasure
  let b₀ := K.piecewise b (fun _=>0)
  have hb₀ : Measurable b₀ := (hb.mono hB).measurable_piecewise continuousOn_const isClosed_closedBall.measurableSet
  obtain ⟨C,hC⟩ := (isCompact_closedBall z (4*r)).exists_bound_of_continuousOn (hb.mono hB)
  have hC₀ : ∀ y,‖b₀ y‖ ≤ max C 0 := by
    intro y
    by_cases hy : y∈K
    · rw [show b₀ y=b y from piecewise_eq_of_mem _ _ _ hy];exact (hC y hy).trans (le_max_left _ _)
    · rw [show b₀ y=0 from piecewise_eq_of_notMem _ _ _ hy,norm_zero];exact le_max_right _ _
  let t (n : ℕ) := ((n:ℝ)+1)⁻¹
  have ht0 (n : ℕ) : 0<t n := by unfold t;positivity
  let Pn (n : ℕ) (p : BumpBall×UnitCircle) := z+t n • p.1.val+r • p.2.val
  let P₀ (p : BumpBall×UnitCircle) := z+r • p.2.val
  have hGeom (n : ℕ) (ht : t n≤r/4) (p : BumpBall×UnitCircle) : Pn n p∈K := by
    have hu : ‖p.1.val‖≤1 := by simpa [mem_closedBall,dist_zero_right] using p.1.property
    have hv : ‖p.2.val‖=1 := by simpa [mem_sphere,dist_zero_right] using p.2.property
    change ‖z+t n • p.1.val+r • p.2.val-z‖≤4*r
    rw [show z+t n • p.1.val+r • p.2.val-z=t n • p.1.val+r • p.2.val by abel]
    exact (norm_add_le _ _).trans (by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (ht0 n),abs_of_pos hr,hv,mul_one];linarith [mul_le_of_le_one_right (ht0 n).le hu])
  have hGeom₀ (p : BumpBall×UnitCircle) : P₀ p∈K := by
    have hv : ‖p.2.val‖=1 := by simpa [mem_sphere,dist_zero_right] using p.2.property
    rw [show P₀ p=z+r • p.2.val from rfl,mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hv,mul_one];linarith
  have hEq : ∀ᶠ n in atTop,(∫ y,b y*circleTest (U:=V) z r n y)=∫ p,b (Pn n p)∂μ := by
    filter_upwards [scales_limit.eventually (Iio_mem_nhds (show 0<r/4 by positivity))] with n hn
    let φ := circleTest (U:=V) z r n
    have hBall : closedBall z (r+t n)⊆points V := (closedBall_subset_closedBall (by linarith)).trans hB
    have hφ : ∀ w,φ w=circleKernel (t n) (z,r) w := circleTest_apply z hr n hBall
    have hφS : tsupport (φ:ℂ→ℝ)⊆K := by
      rw [show (φ:ℂ→ℝ)=circleKernel (t n) (z,r) from funext hφ]
      exact (by simpa only [abs_of_pos hr] using circleKernel_support (ht0 n) (z,r)).trans (closedBall_subset_closedBall (by linarith))
    have hInt : (∫ y,b y*φ y)=∫ y,b₀ y*φ y := by
      apply integral_congr
      intro y
      by_cases hy : y∈K
      · rw [show b₀ y=b y from piecewise_eq_of_mem _ _ _ hy]
      · rw [image_eq_zero_of_notMem_tsupport (fun h=>hy (hφS h)),mul_zero,mul_zero]
    rw [hInt,pushed_average (F:=id) measurable_id (ht0 n) z r φ φ hφ (fun a=>rfl) b₀ hb₀ hC₀]
    have hf : Measurable (fun p : ℂ × ℂ=>b₀ (z+t n • p.1+r • p.2)) := hb₀.comp (by fun_prop)
    haveI : IsProbabilityMeasure base := base_probability
    have hI := Integrable.of_bound hf.aestronglyMeasurable (max C 0) (ae_of_all _ fun p=>hC₀ _)
    rw [←integral_prod _ hI,←compact_parameter_law,integral_map (by fun_prop : Measurable (fun p : BumpBall×UnitCircle=>(p.1.val,p.2.val))).aemeasurable hf.aestronglyMeasurable]
    apply integral_congr
    intro p
    exact piecewise_eq_of_mem _ _ _ (hGeom n hn.le p)
  have hLimit : (∫ p,b (P₀ p)∂μ)=circleAddition b (z,r) := by
    unfold circleAddition μ P₀
    rw [←integral_map measurable_snd.aemeasurable ((hb.mono hB).comp (by fun_prop) (fun v _=>hGeom₀ (default,v)) |> continuousOn_univ.mp).aestronglyMeasurable,Measure.map_snd_prod]
    simp
  rw [←hLimit]
  refine (show Tendsto (fun n=>∫ p,b (Pn n p)∂μ) atTop (𝓝 (∫ p,b (P₀ p)∂μ)) from ?_).congr' hEq.symm
  have hUc := (isCompact_closedBall z (4*r)).uniformContinuousOn_of_continuous (hb.mono hB)
  have hfc : Continuous (fun p : BumpBall×UnitCircle=>b (P₀ p)) := continuousOn_univ.mp
    ((hb.mono hB).comp (by fun_prop) (fun p _=>hGeom₀ p))
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,hMod⟩ := Metric.uniformContinuousOn_iff.1 hUc (ε/2) (half_pos hε)
  filter_upwards [scales_limit.eventually (Iio_mem_nhds (show 0<r/4 by positivity)),scales_limit.eventually (Iio_mem_nhds hδ)] with n hn hnδ
  have hc : Continuous (fun p : BumpBall×UnitCircle=>b (Pn n p)) := continuousOn_univ.mp
    ((hb.mono hB).comp (by fun_prop) (fun p _=>hGeom n hn.le p))
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (integral_close μ hc hfc (ε:=ε/2) ?_) (half_lt_self hε)
  intro p
  rw [←dist_eq_norm]
  apply (hMod (hGeom n hn.le p) (hGeom₀ p) ?_).le
  have hu : ‖p.1.val‖≤1 := by simpa [mem_closedBall,dist_zero_right] using p.1.property
  change ‖Pn n p-P₀ p‖<δ
  rw [show Pn n p-P₀ p=t n • p.1.val by unfold Pn P₀;abel,norm_smul,Real.norm_eq_abs,abs_of_pos (ht0 n)]
  exact (mul_le_of_le_one_right (ht0 n).le hu).trans_lt hnδ

/-- The transformed scalar is exactly the common raw chart reading
plus the continuous addition, at every sufficiently buffered circle. -/
theorem chart_scalar {U V : Window} {g : Fld U} (hg : Common U g)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) {b : ℂ→ℝ} (hb : ContinuousOn b (points V))
    {z : ℂ} {r : ℝ} (hr : 0<r) (hB : closedBall z (4*r)⊆points V) :
    Tendsto (fun n=>pullAdd V F b g (circleTest (U:=V) z r n)) atTop
      (𝓝 (rawRead g (chartAt hF (z,r))+circleAddition b (z,r))) ∧
    quantumCircle (pullAdd V F b g) z r=rawRead g (chartAt hF (z,r))+circleAddition b (z,r) := by
  obtain ⟨p,hp⟩ := local_class hF hi hm hr hB
  have hz : z∈closedBall z (r/4) := mem_closedBall_self (by positivity)
  have hs : r∈Icc (r/2) (3*r/2) := ⟨by linarith,by linarith⟩
  have hCont := continuous_local_raw hg hF hr hB p (fun w hw s hs=>(hp w hw s hs).2.2)
  let A := closedBall z (r/4)×ˢIcc (r/2) (3*r/2)
  have hA : A∈𝓝 (z,r) := (closedBall_mem_nhds (by positivity)).prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
  have hAt : ContinuousAt (fun q=>rawRead g (chartAt hF q)) (z,r) := (hCont _ ⟨hz,hs⟩).continuousAt hA
  let t (n : ℕ) := ((n:ℝ)+1)⁻¹
  have hAvg : Tendsto (fun n=>∫ u : BumpBall,rawRead g (chartAt hF (z+t n • u.val,r))∂bumpMeasure) atTop
      (𝓝 (rawRead g (chartAt hF (z,r)))) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ,hδ,hMod⟩ := Metric.continuousAt_iff.1 hAt (ε/2) (half_pos hε)
    filter_upwards [scales_limit.eventually (Iio_mem_nhds (show 0<r/4 by positivity)),scales_limit.eventually (Iio_mem_nhds hδ)] with n hn hnδ
    have hMap (u : BumpBall) : (z+t n • u.val,r)∈A := by
      have hu : ‖u.val‖≤1 := by simpa [mem_closedBall,dist_zero_right] using u.property
      refine ⟨?_,hs⟩
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by unfold t;positivity)]
      exact (mul_le_of_le_one_right (by unfold t;positivity) hu).trans hn.le
    have hC := hCont.comp_continuous (by fun_prop : Continuous (fun u : BumpBall=>(z+t n • u.val,r))) hMap
    rw [dist_eq_norm,←show (∫ _ : BumpBall,rawRead g (chartAt hF (z,r))∂bumpMeasure)=rawRead g (chartAt hF (z,r)) by simp]
    apply lt_of_le_of_lt (integral_close bumpMeasure hC continuous_const (ε:=ε/2) ?_) (half_lt_self hε)
    intro u
    rw [←dist_eq_norm]
    apply (hMod _ ?_).le
    have hu : ‖u.val‖≤1 := by simpa [mem_closedBall,dist_zero_right] using u.property
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by unfold t;positivity)]
    exact (mul_le_of_le_one_right (by unfold t;positivity) hu).trans_lt hnδ
  have hLim := hAvg.add (addition_limit hb hr hB)
  have hRaw : Tendsto (fun n=>pullAdd V F b g (circleTest (U:=V) z r n)) atTop
      (𝓝 (rawRead g (chartAt hF (z,r))+circleAddition b (z,r))) := by
    apply hLim.congr'
    filter_upwards [scales_limit.eventually (Iio_mem_nhds (show 0<r/4 by positivity))] with n hn
    exact (pushed_class_pairing hg hF hi hm hb hr hB p (hp z hz r hs).2.1
      (fun w hw=>(hp w hw r hs).2.2) n hn.le).symm
  refine ⟨hRaw,?_⟩
  unfold quantumCircle
  apply scalarLimit_eq (hRaw.congr' ?_)
  filter_upwards [scales_limit.eventually (Iio_mem_nhds (show 0<r/4 by positivity))] with n hn
  unfold circleTerm
  rw [if_pos ⟨hr,(closedBall_subset_closedBall (by linarith)).trans hB⟩]

end IGBlueprint.Lib.N76_1ChartScalar

#print axioms IGBlueprint.Lib.N76_1ChartScalar.circleAddition
#print axioms IGBlueprint.Lib.N76_1ChartScalar.chart_scalar
