import IGBlueprint.S25Bank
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

/-- The odd reflection of `f` across the real axis (zero on the axis). -/
def oddExt (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  if 0 < z.im then f z else if z.im < 0 then -f (star z) else 0

theorem im_star (z : ℂ) : (star z).im = -z.im := Complex.conj_im z

theorem oddExt_of_pos {f : ℂ → ℝ} {z : ℂ} (h : 0 < z.im) : oddExt f z = f z := if_pos h

theorem oddExt_of_neg {f : ℂ → ℝ} {z : ℂ} (h : z.im < 0) : oddExt f z = -f (star z) := by
  rw [oddExt, if_neg (not_lt.2 h.le), if_pos h]

theorem isOpen_halfDisk (r : ℝ) : IsOpen (halfDisk r) := by
  show IsOpen ({z : ℂ | 0 < z.im} ∩ Metric.ball 0 r)
  exact (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball

theorem mem_halfDisk {r : ℝ} {z : ℂ} : z ∈ halfDisk r ↔ 0 < z.im ∧ z ∈ Metric.ball (0 : ℂ) r :=
  Iff.rfl

theorem halfDisk_subset_ball (r : ℝ) : halfDisk r ⊆ Metric.ball (0 : ℂ) r := fun _ h => h.2

theorem star_mem_ball {r : ℝ} {z : ℂ} (h : z ∈ Metric.ball (0 : ℂ) r) :
    star z ∈ Metric.ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff] at h ⊢
  rwa [norm_star]

/-- The lower half disk. -/
def lowDisk (r : ℝ) : Set ℂ := {z : ℂ | z.im < 0} ∩ Metric.ball 0 r

theorem isOpen_lowDisk (r : ℝ) : IsOpen (lowDisk r) :=
  (isOpen_lt Complex.continuous_im continuous_const).inter Metric.isOpen_ball

/-- **Removability from weak harmonicity.** If the odd reflection of a harmonic function on the
half disk is locally integrable on the disk and annihilates Laplacians of test functions, then it
is (a.e.) an odd harmonic function on the disk extending `f`, and `f` tends to `0` at every point
of the diameter. -/
theorem removable_of_weak {r : ℝ} {f : ℂ → ℝ} (hf : Harmonic (halfDisk r) f)
    (hloc : LocallyIntegrableOn (oddExt f) (Metric.ball (0 : ℂ) r))
    (hweak : ∀ φ : ℂ → ℝ, φ ∈ QuantumZipper.zeroSpace (Metric.ball (0 : ℂ) r) →
      ∫ z, Δ φ z * oddExt f z = 0) :
    oddAcross r f ∧ ∀ a ∈ Ioo (-r) r, Tendsto f (𝓝[H] (a : ℂ)) (𝓝 0) := by
  let V : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  have hlocV : LocallyIntegrableOn (oddExt f) (V : Set ℂ) volume := hloc
  -- the reflection is weakly harmonic as a distribution
  have hT : ∀ g : LQGMetric.MarkovZB.zsSub (V : Set ℂ),
      Distribution.ofFun V (oddExt f) volume ⊤ (LQGMetric.MarkovHarm.cmTestOn g) = 0 := by
    intro g
    rw [Distribution.ofFun_apply hlocV]
    show ∫ x, (-(2 * π)⁻¹ * Δ (g : ℂ → ℝ) x) • oddExt f x = 0
    simp_rw [smul_eq_mul, mul_assoc]
    rw [integral_const_mul, hweak _ (show (g : ℂ → ℝ) ∈ QuantumZipper.zeroSpace
      (Metric.ball (0 : ℂ) r) from g.2), mul_zero]
  obtain ⟨g, hg, hrep⟩ :=
    LQGMetric.MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero _ hT
  have hgc : ContinuousOn g (Metric.ball (0 : ℂ) r) := hg.continuousOn
  have hfc : ContinuousOn f (halfDisk r) := hf.continuousOn
  have hgloc : LocallyIntegrableOn g (V : Set ℂ) volume :=
    hgc.locallyIntegrableOn Metric.isOpen_ball.measurableSet
  -- the reflection equals `g` almost everywhere on the disk
  have heq : Distribution.ofFun V (oddExt f) volume ⊤ = Distribution.ofFun V g volume ⊤ := by
    ext φ
    rw [hrep φ, Distribution.ofFun_apply hgloc]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show g x * φ x = φ x • g x
    rw [smul_eq_mul, mul_comm]
  have hae : oddExt f =ᵐ[volume.restrict (Metric.ball (0 : ℂ) r)] g :=
    Distribution.ofFun_injective hlocV hgloc heq
  -- on the upper half disk `g = f`
  have hup : EqOn f g (halfDisk r) := by
    have h1 := Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset (halfDisk_subset_ball r) hae) (isOpen_halfDisk r)
      (hfc.congr fun z hz => oddExt_of_pos hz.1) (hgc.mono (halfDisk_subset_ball r))
    exact fun z hz => (oddExt_of_pos hz.1).symm.trans (h1 hz)
  -- on the lower half disk `g = -f ∘ star`
  have hlow : ∀ z ∈ lowDisk r, g z = -f (star z) := by
    have hsub : lowDisk r ⊆ Metric.ball (0 : ℂ) r := fun _ h => h.2
    have hmaps : MapsTo star (lowDisk r) (halfDisk r) := fun z hz =>
      ⟨by show 0 < (star z).im; rw [im_star]; exact neg_pos.2 hz.1, star_mem_ball hz.2⟩
    have hc : ContinuousOn (fun z => -f (star z)) (lowDisk r) :=
      (hfc.comp continuous_star.continuousOn hmaps).neg
    have h1 := Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset hsub hae) (isOpen_lowDisk r)
      (hc.congr fun z hz => oddExt_of_neg hz.1) (hgc.mono hsub)
    exact fun z hz => ((oddExt_of_neg hz.1).symm.trans (h1 hz)).symm
  -- oddness off the axis
  have hodd_off : ∀ w ∈ Metric.ball (0 : ℂ) r, w.im ≠ 0 → g (star w) = -g w := by
    intro w hw him
    rcases lt_or_gt_of_ne him with hneg | hpos
    · have hs : star w ∈ halfDisk r :=
        ⟨by show 0 < (star w).im; rw [im_star]; linarith, star_mem_ball hw⟩
      rw [← hup hs, hlow w ⟨hneg, hw⟩, neg_neg]
    · have hs : star w ∈ lowDisk r :=
        ⟨by show (star w).im < 0; rw [im_star]; linarith, star_mem_ball hw⟩
      rw [hlow _ hs, star_star, hup ⟨hpos, hw⟩]
  -- oddness on the axis, by continuity from above
  have hzero : ∀ w ∈ Metric.ball (0 : ℂ) r, w.im = 0 → g w = 0 := by
    intro w hw him
    have hsw : star w = w := Complex.ext rfl (by rw [im_star, him, neg_zero])
    have hgw : ContinuousAt g w := hgc.continuousAt (Metric.isOpen_ball.mem_nhds hw)
    have hcs : ContinuousAt (fun z => g (star z)) w :=
      ContinuousAt.comp (g := g) (f := star) (by rw [hsw]; exact hgw)
        continuous_star.continuousAt
    have hcont : ContinuousAt (fun z => g (star z) + g z) w := hcs.add hgw
    haveI : (𝓝[H] w).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      show w ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOfPred_lt_im]
      show (0 : ℝ) ≤ w.im
      rw [him]
    have hev : (fun z => g (star z) + g z) =ᶠ[𝓝[H] w] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hw)] with z hz1 hz2
      have hz : 0 < z.im := hz1
      show g (star z) + g z = 0
      rw [hodd_off z hz2 hz.ne', neg_add_cancel]
    have h1 := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hev.symm)
    simp only [hsw] at h1
    linarith
  have hodd : ∀ w ∈ Metric.ball (0 : ℂ) r, g (star w) = -g w := by
    intro w hw
    by_cases him : w.im = 0
    · have hsw : star w = w := Complex.ext rfl (by rw [im_star, him, neg_zero])
      rw [hsw, hzero w hw him, neg_zero]
    · exact hodd_off w hw him
  refine ⟨⟨g, hg, fun z hz => (hup hz).symm, hodd⟩, fun a ha => ?_⟩
  have haball : (a : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.2 ⟨ha.1, ha.2⟩
  have hga : g a = 0 := hzero _ haball (Complex.ofReal_im a)
  have hgt : Tendsto g (𝓝[H] (a : ℂ)) (𝓝 0) := by
    have h := (hgc.continuousAt (Metric.isOpen_ball.mem_nhds haball)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := H))
    rwa [hga] at h
  refine hgt.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds haball)] with z hz1 hz2
  exact (hup ⟨hz1, hz2⟩).symm

/-! ### Local integrability of the reflection -/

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
