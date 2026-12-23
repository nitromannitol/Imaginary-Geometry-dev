import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinSmear

/-!
# Node 76.1, step 2c: the reading of a pushed circle test

`smeared`: the push-forward of the mollified circle test under a holomorphic chart is read as the average,
over the bump, of the limit readings of the image circles.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace QuantumZipper LQGMetric
open scoped ENNReal NNReal Classical Distributions

namespace IGBlueprint.Lib.N76_1Fin

open N76_1CircleIndex N76_1ZeroWidth N76_1TargetSmooth N76_1TargetBuffer N76_1TargetContinuity
  N76_1CircleRead N76_1TestContinuity N76_1ChartIndex N76_1MollifierMass

/-- The bump law at scale `s` lives on the disk of radius `s`. -/
theorem ae_bump_norm {s : ℝ} (hs : 0 < s) : ∀ᵐ y ∂weight volume (scaledBump s), ‖y‖ ≤ s := by
  rw [← N76_1BumpScale.bump_scale_law hs, ae_map_iff (by fun_prop)
    (measurableSet_le measurable_norm measurable_const)]
  filter_upwards [N76_1BumpScale.unit_bump_ae] with u hu
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_of_le_one_right hs.le hu

section
variable {U V : Window} {F : ℂ → ℂ} {z : ℂ} {r ρ t : ℝ}

/-- The image point of a point of the unit disk and a point of the unit circle. -/
def imgPt (F : ℂ → ℂ) (z : ℂ) (r t : ℝ) (p : closedBall (0 : ℂ) 1 × ℂ) : ℂ :=
  circleEval (curve F (z + t • p.1.val) r, 0) p.2

theorem shift_ball {R : ℝ} (ht : 0 < t) (h : t + R ≤ ρ) (a : closedBall (0 : ℂ) 1) :
    closedBall (z + t • a.val) R ⊆ closedBall z ρ := by
  refine ball_in ?_
  have ha : ‖a.val‖ ≤ 1 := mem_closedBall_zero_iff.1 a.property
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  nlinarith

theorem imgPt_eq (hF : DifferentiableOn ℂ F (points V)) (hr : 0 < r) (ht : 0 < t) (hrt : t + r ≤ ρ)
    (hρ : closedBall z ρ ⊆ points V) (a : closedBall (0 : ℂ) 1) {v : ℂ} (hv : ‖v‖ = 1) :
    imgPt F z r t (a, v) = F (z + t • a.val + r • v) := by
  let u : UnitCircle := ⟨v, by simpa [mem_sphere, dist_zero_right] using hv⟩
  change circleEval (curve F (z + t • a.val) r, 0) u.val = _
  rw [circleEval_coe]
  exact curve_apply hF hr.le ((shift_ball ht hrt a).trans hρ) u

theorem measurable_imgPt (hF : DifferentiableOn ℂ F (points V)) (hr : 0 < r) (ht : 0 < t)
    (hrt : t + r ≤ ρ) (hρ : closedBall z ρ ⊆ points V) : Measurable (imgPt F z r t) := by
  let E : Set (closedBall (0 : ℂ) 1 × ℂ) := {p | ‖p.2‖ = 1}
  have hE : MeasurableSet E :=
    measurableSet_eq_fun (measurable_norm.comp measurable_snd) measurable_const
  have h : imgPt F z r t = E.piecewise (fun p => F (z + t • p.1.val + r • p.2)) fun _ => 0 := by
    funext p
    by_cases hp : p ∈ E
    · rw [piecewise_eq_of_mem _ _ _ hp]
      exact imgPt_eq hF hr ht hrt hρ p.1 hp
    · rw [piecewise_eq_of_notMem _ _ _ hp]
      change Function.extend (Subtype.val : UnitCircle → ℂ) _ (fun _ => 0) p.2 = 0
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨u, hu⟩
      exact hp (show ‖p.2‖ = 1 by rw [← hu]; simp)
  rw [h]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hE
  refine hF.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun p hp => hρ ?_
  refine shift_ball ht hrt p.1 ?_
  have : ‖p.2‖ = 1 := hp
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, this, mul_one,
    Real.norm_eq_abs, abs_of_pos hr]

/-- The integral of a bounded function against the pushed test. -/
theorem push_integral (hF : DifferentiableOn ℂ F (points V)) (hr : 0 < r) (ht : 0 < t)
    (hrt : t + r ≤ ρ) (hρ : closedBall z ρ ⊆ points V) (φ : Test V)
    (hφ : ∀ w, φ w = circleKernel t (z, r) w) (ψ : Test U)
    (hpush : ∀ a : ℂ → ℝ, ∫ w, a w * ψ w = ∫ w, a (F w) * φ w) {a : ℂ → ℝ} (ha : Measurable a)
    {C : ℝ} (hC : ∀ w, ‖a w‖ ≤ C) :
    ∫ w, a w * ψ w = ∫ p, a (imgPt F z r t p) ∂betaA.prod (circleUnif 0 1) := by
  let Fm : ℂ → ℂ := (points V).piecewise F fun _ => 0
  have hFm : Measurable Fm := ContinuousOn.measurable_piecewise hF.continuousOn continuousOn_const
    V.isOpen.measurableSet
  have hFe : ∀ w ∈ points V, Fm w = F w := fun w hw => piecewise_eq_of_mem _ _ _ hw
  have h1 := N76_1SourceMixture.pushed_average hFm ht z r φ ψ hφ (fun a => by
    rw [hpush a]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ points V
    · simp only [hFe w hw]
    · have h0 : φ w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (φ.tsupport_subset h)
      simp only [h0, mul_zero]) a ha hC
  have hM := measurable_imgPt hF hr ht hrt hρ
  rw [h1, integral_prod (fun p => a (imgPt F z r t p)) (Integrable.of_bound (ha.comp hM).aestronglyMeasurable C
    (ae_of_all _ fun p => hC _))]
  change ∫ u, _ ∂beta = _
  rw [← integral_betaA]
  refine integral_congr_ae (ae_of_all _ fun a' => integral_congr_ae ?_)
  filter_upwards [ae_unit_circle] with v hv
  simp only [imgPt_eq hF hr ht hrt hρ a' hv]
  rw [hFe]
  refine hρ (shift_ball ht hrt a' ?_)
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
    Real.norm_eq_abs, abs_of_pos hr]

theorem smeared {h : Fld U} (hh : ChartGood h) (hF : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) (hm : MapsTo F (points V) (points U)) (hr : 0 < r) (ht : 0 < t)
    (hrt : t + r < ρ) (hρ : closedBall z ρ ⊆ points V) (φ : Test V)
    (hφ : ∀ w, φ w = circleKernel t (z, r) w) (ψ : Test U)
    (hψs : tsupport (ψ : ℂ → ℝ) ⊆ F '' tsupport (φ : ℂ → ℝ))
    (hpush : ∀ a : ℂ → ℝ, ∫ w, a w * ψ w = ∫ w, a (F w) * φ w) :
    h ψ = ∫ u, rawRead h (curve F (z + t • u) r) ∂beta := by
  obtain ⟨B, k, m, hR⟩ := exists_room hF hi hm hρ
  obtain ⟨i, hi'⟩ := (((rr_tendsto.const_mul r).const_add t).eventually
    (Iio_mem_nhds (show t + r * 1 < ρ by rwa [mul_one]))).exists
  obtain ⟨l, hl⟩ := (mm_tendsto.eventually (Iio_mem_nhds (mul_pos hR.pos hr))).exists
  have hi'' : t + r * rr i ≤ ρ := (show t + r * rr i < ρ from hi').le
  obtain ⟨M, -, hM⟩ := class_control hh i B k l
  have ha0 := aa_pos k
  let c : closedBall (0 : ℂ) 1 → CurveIndex := fun a => curve F (z + t • a.val) r
  have hg : ∀ a s, 0 < s → s ≤ aa k →
      (c a, s) ∈ good U (rr i) ((B : ℝ) + 1) (aa k) (mm l) 0 := fun a s hs hsa =>
    curve_good hF hρ hR hr (one_lt_rr i).le (shift_ball ht hi'' a)
      (by rw [pow_zero, mul_one]; exact (show mm l < m * r from hl).le) hs hsa
  have hcB : ∀ a : closedBall (0 : ℂ) 1, closedBall (z + t • a.val) r ⊆ closedBall z ρ :=
    fun a => shift_ball ht hrt.le a
  have hc : Continuous c := by
    refine Metric.continuous_iff.2 fun a ε hε => ?_
    obtain ⟨η, hη, he⟩ := chartCurve_modulus hF (isCompact_closedBall z ρ) hρ ε hε
    refine ⟨η / t, div_pos hη ht, fun a' ha' => ?_⟩
    show dist (curve F _ r) (curve F _ r) < ε
    rw [curve_eq hF hr.le ((hcB a').trans hρ), curve_eq hF hr.le ((hcB a).trans hρ)]
    refine he _ _ _ _ _ _ (hcB a') (hcB a) ?_
    rw [sub_self, abs_zero, add_zero, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht, mul_comm, ← lt_div_iff₀ ht, ← dist_eq_norm]
    exact ha'
  let s : ℕ → ℝ := fun n => aa (k + n)
  have hs0 : ∀ n, 0 < s n := fun n => aa_pos _
  have hsa : ∀ n, s n ≤ aa k := fun n => by
    simp only [s, aa]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hslim : Tendsto s atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat k).2 aa_tendsto
    simpa only [s, add_comm k] using this
  let ν : ℕ → Measure ℂ := fun n => weight volume (scaledBump (s n))
  have hνp : ∀ n, IsProbabilityMeasure (ν n) := fun n =>
    N76_1TargetDensity.bump_probability (hs0 n)
  let law : Measure ℂ := (betaA.prod (circleUnif 0 1)).map (imgPt F z r t)
  have hIm := measurable_imgPt hF hr ht hrt.le hρ
  have hlawp : IsProbabilityMeasure law := 
    ⟨by rw [Measure.map_apply hIm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hbufm : MeasurableSet (buffer U ((B : ℝ) + 1) (aa k)) := (isCompact_buffer _ _ _).measurableSet
  have hlaw : ∀ᵐ v ∂law, v ∈ buffer U ((B : ℝ) + 1) (aa k) := by
    refine (ae_map_iff hIm.aemeasurable (p := fun v => v ∈ buffer U ((B : ℝ) + 1) (aa k)) hbufm).2 ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_unit_circle] with p hp
    rw [show p = (p.1, p.2) from rfl, imgPt_eq hF hr ht hrt.le hρ p.1 hp]
    refine hR.buf _ (hcB p.1 ?_)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hp, mul_one,
      Real.norm_eq_abs, abs_of_pos hr]
  have hψc : tsupport (ψ : ℂ → ℝ) ⊆ (carrier U ((B : ℝ) + 1) (aa k) : Set ℂ) := by
    refine hψs.trans (Subset.trans ?_ (buffer_sub_carrier ha0))
    rintro _ ⟨w, hw, rfl⟩
    refine hR.buf w ?_
    have h1 : (φ : ℂ → ℝ) = circleKernel t (z, r) := funext hφ
    rw [h1] at hw
    have h2 := circleKernel_support ht (z, r) hw
    rw [abs_of_pos hr] at h2
    exact closedBall_subset_closedBall (by linarith) h2
  let ψK := cTest (U := U) (B := (B : ℝ) + 1) (a := aa k) (ψ : ℂ → ℝ) ψ.contDiff hψc
  let ψs : ℕ → 𝓓^{⊤}_{carrier U ((B : ℝ) + 1) (aa k)}(ℂ, ℝ) := fun n =>
    cTest (targetKernel (s n) law) (targetKernel_smooth (hs0 n) law)
      (kernel_support (hs0 n) (hsa n) hlaw)
  let x : ℕ → closedBall (0 : ℂ) 1 → good U (rr i) ((B : ℝ) + 1) (aa k) (mm l) 0 :=
    fun n a => ⟨(c a, s n), hg a (s n) (hs0 n) (hsa n)⟩
  have hx : ∀ n, Continuous (x n) := fun n =>
    (hc.prodMk continuous_const).subtype_mk _
  have hψ : ∀ n w, ψs n w = ∫ y, ψK (w - y) ∂ν n := by
    intro n w
    obtain ⟨C, hC⟩ := (scaledBump_smooth (s n)).continuous.bounded_above_of_compact_support
      (scaledBump_compact (hs0 n))
    have h1 := push_integral hF hr ht hrt.le hρ φ hφ ψ hpush
      (a := fun v => scaledBump (s n) (w - v))
      ((scaledBump_smooth (s n)).continuous.measurable.comp (measurable_const.sub measurable_id))
      (fun v => hC _)
    have h2 : ψs n w = ∫ p, scaledBump (s n) (w - imgPt F z r t p) ∂betaA.prod (circleUnif 0 1) := by
      change ∫ v, scaledBump (s n) (w - v) ∂law = _
      exact integral_map (f := fun v => scaledBump (s n) (w - v)) hIm.aemeasurable
        ((scaledBump_smooth (s n)).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
    have h3 : ∫ y, ψK (w - y) ∂ν n = ∫ y, scaledBump (s n) y * ψK (w - y) :=
      GoodSample.integral_withDensity_ofReal (scaledBump_smooth (s n)).continuous.measurable
        (scaledBump_nonneg (hs0 n)) _
    rw [h2, ← h1, h3, ← integral_sub_left_eq_self (fun y => scaledBump (s n) y * ψK (w - y)) volume w]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [sub_sub_cancel]
    rfl
  have hmain := N76_1AverageIdentification.identify_average (carrier_sub ha0) h betaA ψK ψs ν hslim
    (fun n => ae_bump_norm (hs0 n)) hψ (fun n a => kTest (x n a))
    (fun n => continuous_kTest.comp (hx n))
    (fun n j => N76_1MixtureTest.mixture_jets betaA (circleUnif 0 1) (hs0 n) (imgPt F z r t) hIm
      (fun a => kTest (x n a)) (continuous_kTest.comp (hx n)) (ψs n) (fun _ _ => rfl) (fun _ => rfl) j)
    (fun a => rawRead h (c a))
    (by
      refine Metric.continuous_iff.2 fun a ε hε => ?_
      obtain ⟨δ, hδ, hd⟩ := (hM 0).1 ε hε
      obtain ⟨η, hη, he⟩ := Metric.continuous_iff.1 hc a δ hδ
      exact ⟨η, hη, fun a' ha' => hd _ (hg a' _ ha0 le_rfl) _ (hg a _ ha0 le_rfl) (he a' ha')⟩)
    (by
      intro ε hε
      obtain ⟨δ, hδ, hd⟩ := (hM 0).2.2 ε hε
      filter_upwards [hslim.eventually (Iio_mem_nhds hδ)] with n hn a
      rw [kTest_read ha0]
      exact (hd _ _ (hg a (s n) (hs0 n) (hsa n)) hn).le)
  have hψe : TestFunction.ofSupportedIn (carrier_sub ha0) ψK = ψ := by ext w; rfl
  rw [hψe] at hmain
  rw [hmain, ← integral_betaA]

end

end IGBlueprint.Lib.N76_1Fin
