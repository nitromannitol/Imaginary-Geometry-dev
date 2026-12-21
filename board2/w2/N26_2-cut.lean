import IGBlueprint.S25Bank
import IGBlueprint.Lib.N26_2Base
import LQGMetric.Field.MarkovWeyl3

/-!
# Helpers for node 26.2 (an isolated exceptional boundary access)

The removable-access half of 26.2 runs through the odd reflection `oddExt f` of a harmonic
function `f` on the half disk. If the reflection is locally integrable on the disk and weakly
harmonic there, Weyl's lemma (Leo's `MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero`) gives a
harmonic function on the disk equal to it almost everywhere; continuity then shows that this
function extends `f`, is odd, and vanishes on the diameter (`removable_of_weak`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Laplacian
open scoped Real Distributions

namespace IGBlueprint.Lib.N26_2

open IGBlueprint

/-- The chart bound of 26.2, restated with the body of `IGBlueprint.chartBound`
(`S26Reflection.lean`, which this file must not import). -/
def chartBound (f : ℂ → ℝ) (r : ℝ) :=
  ∀ u ∈ Ioo 0 r, ∃ C : ℝ, 0 < C ∧
    ∀ z ∈ halfDisk u, |f z| ≤ C * (1 + max 0 (-Real.log z.im))

/-- The logarithmic bound in the imaginary part is integrable on every disk. -/
theorem integrableOn_logIm {u : ℝ} (C : ℝ) (hu : 0 < u) :
    IntegrableOn (fun z : ℂ => C * (1 + |Real.log z.im|)) (Metric.ball 0 u) := by
  haveI : IsFiniteMeasure (volume.restrict (Icc (-u) u)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hlog : IntegrableOn Real.log (Icc (-u) u) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).1
      intervalIntegral.intervalIntegrable_log'
  have hg : Integrable (fun y : ℝ => C * (1 + |Real.log y|)) (volume.restrict (Icc (-u) u)) :=
    ((integrable_const (1 : ℝ)).add hlog.abs).const_mul C
  have hS : IntegrableOn (fun p : ℝ × ℝ => C * (1 + |Real.log p.2|)) (Icc (-u) u ×ˢ Icc (-u) u) := by
    show Integrable _ ((volume : Measure (ℝ × ℝ)).restrict (Icc (-u) u ×ˢ Icc (-u) u))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hg.comp_snd _
  have hpre := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding).2 hS
  refine hpre.mono_set fun z hz => ?_
  rw [mem_ball_zero_iff] at hz
  show (z.re, z.im) ∈ Icc (-u) u ×ˢ Icc (-u) u
  exact ⟨abs_le.1 ((Complex.abs_re_le_norm z).trans hz.le),
    abs_le.1 ((Complex.abs_im_le_norm z).trans hz.le)⟩

/-- The real axis is a null set. -/
theorem volume_im_eq_zero : volume {z : ℂ | z.im = 0} = 0 := by
  have e1 : {z : ℂ | z.im = 0} = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {0}) := by
    ext z; simp
  rw [e1, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (MeasurableSet.prod MeasurableSet.univ (measurableSet_singleton (0 : ℝ))).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

theorem aestronglyMeasurable_oddExt {r u : ℝ} (hur : u ≤ r) {f : ℂ → ℝ}
    (hf : Harmonic (halfDisk r) f) :
    AEStronglyMeasurable (oddExt f) (volume.restrict (Metric.ball (0 : ℂ) u)) := by
  have hfc : ContinuousOn f (halfDisk r) := hf.continuousOn
  have hO : IsOpen (Metric.ball (0 : ℂ) u ∩ {z | z.im ≠ 0}) :=
    Metric.isOpen_ball.inter (isOpen_ne_fun Complex.continuous_im continuous_const)
  have hcont : ContinuousOn (oddExt f) (Metric.ball (0 : ℂ) u ∩ {z | z.im ≠ 0}) := by
    intro z hz
    have hzr : z ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball hur hz.1
    rcases lt_or_gt_of_ne (show z.im ≠ 0 from hz.2) with hneg | hpos
    · have hs : star z ∈ halfDisk r :=
        ⟨by show 0 < (star z).im; rw [im_star]; linarith, star_mem_ball hzr⟩
      have hfa : ContinuousAt f (star z) := hfc.continuousAt ((isOpen_halfDisk r).mem_nhds hs)
      have h1 : ContinuousAt (fun w => -f (star w)) z :=
        (ContinuousAt.comp (g := f) (f := star) hfa continuous_star.continuousAt).neg
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds
        (show z ∈ {w : ℂ | w.im < 0} from hneg)] with w hw
      exact (oddExt_of_neg hw).symm
    · have hfa : ContinuousAt f z := hfc.continuousAt ((isOpen_halfDisk r).mem_nhds ⟨hpos, hzr⟩)
      refine (hfa.congr ?_).continuousWithinAt
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (show z ∈ {w : ℂ | 0 < w.im} from hpos)] with w hw
      exact (oddExt_of_pos hw).symm
  have hae : Metric.ball (0 : ℂ) u =ᵐ[volume] (Metric.ball (0 : ℂ) u ∩ {z | z.im ≠ 0}) := by
    refine ae_eq_set.2 ⟨measure_mono_null (fun z hz => ?_) volume_im_eq_zero, ?_⟩
    · by_contra h
      exact hz.2 ⟨hz.1, h⟩
    · rw [diff_eq_empty.2 inter_subset_left, measure_empty]
  rw [Measure.restrict_congr_set hae]
  exact hcont.aestronglyMeasurable hO.measurableSet

/-- **Local integrability of the odd reflection**, from the chart bound. -/
theorem locallyIntegrableOn_oddExt {r : ℝ} {f : ℂ → ℝ} (hf : Harmonic (halfDisk r) f)
    (hb : chartBound f r) : LocallyIntegrableOn (oddExt f) (Metric.ball (0 : ℂ) r) := by
  intro x hx
  rw [mem_ball_zero_iff] at hx
  obtain ⟨u, hxu, hur⟩ := exists_between hx
  have hu : 0 < u := (norm_nonneg x).trans_lt hxu
  obtain ⟨C, hC, hbd⟩ := hb u ⟨hu, hur⟩
  have key : ∀ w ∈ halfDisk u, |f w| ≤ C * (1 + |Real.log w.im|) := fun w hw =>
    (hbd w hw).trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (1 : ℝ)) (max_le (abs_nonneg _) (neg_le_abs _))) hC.le)
  refine ⟨Metric.ball 0 u, mem_nhdsWithin_of_mem_nhds
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxu)), ?_⟩
  refine Integrable.mono' (integrableOn_logIm C hu) (aestronglyMeasurable_oddExt hur.le hf)
    ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 (Eventually.of_forall fun z hz => ?_))
  rw [Real.norm_eq_abs]
  rcases lt_trichotomy z.im 0 with hneg | h0 | hpos
  · rw [oddExt_of_neg hneg, abs_neg]
    have hs : star z ∈ halfDisk u :=
      ⟨by show 0 < (star z).im; rw [im_star]; linarith, star_mem_ball hz⟩
    have h1 := key _ hs
    rwa [im_star, Real.log_neg_eq_log] at h1
  · have h2 : oddExt f z = 0 := by simp [oddExt, h0]
    rw [h2, abs_zero]
    exact mul_nonneg hC.le (by positivity)
  · rw [oddExt_of_pos hpos]
    exact key z ⟨hpos, hz⟩

/-- Removability, with local integrability discharged by the chart bound: only weak harmonicity
of the odd reflection remains as a hypothesis. -/
theorem removable_of_weak_chart {r : ℝ} {f : ℂ → ℝ} (hf : Harmonic (halfDisk r) f)
    (hb : chartBound f r)
    (hweak : ∀ φ : ℂ → ℝ, φ ∈ QuantumZipper.zeroSpace (Metric.ball (0 : ℂ) r) →
      ∫ z, Δ φ z * oddExt f z = 0) :
    oddAcross r f ∧ ∀ a ∈ Ioo (-r) r, Tendsto f (𝓝[H] (a : ℂ)) (𝓝 0) :=
  removable_of_weak hf (locallyIntegrableOn_oddExt hf hb) hweak

end IGBlueprint.Lib.N26_2
