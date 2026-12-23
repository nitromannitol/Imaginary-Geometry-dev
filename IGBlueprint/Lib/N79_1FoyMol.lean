import IGBlueprint.Lib.N79_1FoyRef
import InteractingSLE.GFF.LocalSets.PointVariance

/-!
# Node 79.1, `LayerStep`: the smoothed dipole and its superposition over an arc

`dip r` is the derivative in the direction `I` of a radial bump of radius `r` at the origin. Its translate to a real point `x`, paired over the upper half plane with
the real part of a function which has the limits `I * h` on the axis, gives `h' x` up to a factor (`pair_up`). The superposition `sup r w w'` over the points
between `w` and `w'` gives `h w' - h w` (`pair_sup`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex InnerProductSpace MeasureTheory
open scoped ComplexConjugate ContDiff Convolution

namespace IGBlueprint.Lib.N79_1Foy

open IGBlueprint.Lib.N80GreenUnique InteractingSLE.GFF

/-- The mass of the bump. -/
def mass (r : ℝ) : ℝ := r ^ 2 * bumpMass

theorem mass_pos {r : ℝ} (hr : 0 < r) : 0 < mass r := by have := bumpMass_pos; unfold mass; positivity

/-- The smoothed dipole. -/
def dip (r : ℝ) (z : ℂ) : ℝ := fderiv ℝ (bumpFun 0 r) z I

theorem dip_smooth (r : ℝ) : ContDiff ℝ ∞ (dip r) :=
  ((contDiff_bumpFun 0 r).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem dip_zero {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∉ closedBall (0 : ℂ) r) : dip r z = 0 := by
  have h1 : z ∉ tsupport (fderiv ℝ (bumpFun 0 r)) := fun h => hz (tsupport_bumpFun_subset hr (tsupport_fderiv_subset ℝ h))
  rw [dip, image_eq_zero_of_notMem_tsupport h1]; rfl

theorem dip_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (dip r) :=
  HasCompactSupport.intro (isCompact_closedBall 0 r) fun _ h => dip_zero hr h

theorem dip_conj (r : ℝ) (z : ℂ) : dip r (conj z) = -dip r z := by
  have h0 : bumpFun 0 r ∘ conjCLE = bumpFun 0 r := by
    funext y
    simp [bumpFun, LQGMetric.GM.radProf]
  have hd : ∀ y, DifferentiableAt ℝ (bumpFun 0 r) y := fun y => ((contDiff_bumpFun 0 r).differentiable (by simp)) y
  have h1 : fderiv ℝ (bumpFun 0 r) z I = fderiv ℝ (bumpFun 0 r) (conj z) (conj I) := by
    conv_lhs => rw [← h0]
    rw [((hd (conjCLE z)).hasFDerivAt.comp z conjCLE.hasFDerivAt).fderiv]
    rfl
  rw [dip, dip, h1, conj_I, map_neg, neg_neg]

theorem dip_shift (r : ℝ) (x z : ℂ) : dip r (z - x) = fderiv ℝ (bumpFun x r) z I := by
  have h : bumpFun x r = fun y => bumpFun 0 r (y - x) := by funext y; simp [bumpFun]
  rw [h, fderiv_comp_sub]; rfl

theorem cont_of_ball {g k : ℂ → ℝ} {x : ℂ} {r R : ℝ} (hrR : r < R) (hg : ContinuousOn g (ball x R)) (hk : Continuous k)
    (hz : ∀ z, z ∉ closedBall x r → k z = 0) : Integrable fun z => g z * k z := by
  have hs : ∀ z, z ∉ closedBall x r → g z * k z = 0 := fun z h => by rw [hz z h, mul_zero]
  have hc : HasCompactSupport fun z => g z * k z := HasCompactSupport.intro (isCompact_closedBall x r) hs
  refine Continuous.integrable_of_hasCompactSupport ?_ hc
  refine (hg.mul hk.continuousOn).continuous_of_tsupport_subset isOpen_ball ?_
  exact (closure_minimal (fun z (h : g z * k z ≠ 0) => not_not.1 fun h' => h (hs z h')) isClosed_closedBall).trans (closedBall_subset_ball hrR)

/-- The dipole at `x` paired with the real part of an analytic function. -/
theorem pair_analytic {G : ℂ → ℂ} {x : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hG : AnalyticOnNhd ℂ G (ball x R)) :
    ∫ z, (G z).re * dip r (z - x) = (deriv G x).im * mass r := by
  have hB : closedBall x r ⊆ ball x R := closedBall_subset_ball hrR
  have hbz : ∀ z, z ∉ closedBall x r → bumpFun x r z = 0 := fun z hz => bumpFun_eq_zero hr (by
    rw [mem_closedBall, not_le] at hz; exact hz.le)
  have hD : ∀ z ∈ ball x R, HasFDerivAt (fun y => (G y).re) (reCLM.comp ((deriv G z • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ)) z := fun z hz =>
    reCLM.hasFDerivAt.comp z ((hG z hz).differentiableAt.hasDerivAt.complexToReal_fderiv)
  have hDv : ∀ z ∈ ball x R, fderiv ℝ (fun y => (G y).re) z I = -(deriv G z).im := fun z hz => by
    rw [(hD z hz).fderiv]; simp
  have hbc : Continuous (bumpFun x r) := (contDiff_bumpFun x r).continuous
  have hpt : ∀ z, fderiv ℝ (fun y => (G y).re) z I * bumpFun x r z = (-(deriv G z).im) * bumpFun x r z := fun z => by
    by_cases hz : z ∈ closedBall x r
    · rw [hDv z (hB hz)]
    · rw [hbz z hz, mul_zero, mul_zero]
  have hdc : ContinuousOn (fun z => -(deriv G z).im) (ball x R) := (continuous_im.comp_continuousOn hG.deriv.continuousOn).neg
  have hdz : ∀ z, z ∉ closedBall x r → fderiv ℝ (bumpFun x r) z I = 0 := fun z hz => by
    rw [← dip_shift]; exact dip_zero hr (by simpa [dist_eq] using hz)
  have hdcont : Continuous fun z => fderiv ℝ (bumpFun x r) z I := by
    simp_rw [← dip_shift]; exact (dip_smooth r).continuous.comp (continuous_id.sub continuous_const)
  have hGc : ContinuousOn (fun z => (G z).re) (ball x R) := continuous_re.comp_continuousOn hG.continuousOn
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := (volume : Measure ℂ)) (f := fun z => (G z).re) (g := bumpFun x r) (v := I)
    (by simp_rw [hpt]; exact cont_of_ball hrR hdc hbc hbz) (cont_of_ball hrR hGc hdcont hdz) (cont_of_ball hrR hGc hbc hbz)
    (fun z hz => (hD z (hB (tsupport_bumpFun_subset hr hz))).differentiableAt)
    (fun z _ => ((contDiff_bumpFun x r).differentiable (by simp)) z)
  have h2 := integral_mul_bumpFun_of_harmonic (V := ball x R) isOpen_ball (g := fun z => (deriv G z).im)
    (fun z hz => (hG.deriv z hz).harmonicAt_im) hr hB
  simp_rw [dip_shift, h1, hpt, neg_mul, integral_neg, neg_neg, h2]
  rfl

theorem integral_conj (g : ℂ → ℝ) : ∫ z, g (conj z) = ∫ z, g z :=
  conjLIE.measurePreserving.integral_comp' (f := conjLIE.toMeasurableEquiv) g

/-- An even function has half of its integral above the axis. -/
theorem half_even {g : ℂ → ℝ} (hg : Integrable g) (he : ∀ z, g (conj z) = g z) (h0 : ∀ z : ℂ, z.im = 0 → g z = 0) :
    ∫ z, g z = 2 * ∫ z in up, g z := by
  have h1 : ∀ z, g z = up.indicator g z + up.indicator g (conj z) := fun z => by
    rcases lt_trichotomy z.im 0 with h | h | h
    · have a : z ∉ up := not_lt.2 h.le
      have b : conj z ∈ up := by simpa [up] using h
      rw [indicator_of_notMem a, indicator_of_mem b, zero_add, he]
    · have a : z ∉ up := not_lt.2 h.le
      have b : conj z ∉ up := by simp [up, h]
      rw [indicator_of_notMem a, indicator_of_notMem b, zero_add, h0 z h]
    · have a : z ∈ up := h
      have b : conj z ∉ up := by simpa [up] using h.le
      rw [indicator_of_mem a, indicator_of_notMem b, add_zero]
  have h2 : Integrable (up.indicator g) := hg.indicator isOpen_up.measurableSet
  have h3 : Integrable fun z => up.indicator g (conj z) :=
    (conjLIE.measurePreserving.integrable_comp_emb conjLIE.toHomeomorph.measurableEmbedding).2 h2
  calc ∫ z, g z = ∫ z, (up.indicator g z + up.indicator g (conj z)) := integral_congr_ae (.of_forall h1)
    _ = _ := by rw [integral_add h2 h3, integral_conj (up.indicator g), integral_indicator isOpen_up.measurableSet, two_mul]

/-- What is asked of a function above the axis, near the points between `w` and `w'`. -/
structure Bdry (f : ℂ → ℂ) (h : ℝ → ℝ) (w w' R : ℝ) : Prop where
  diff : ∀ x ∈ uIcc w w', DifferentiableOn ℂ f (ball (x : ℂ) R ∩ up)
  lim : ∀ x ∈ uIcc w w', ∀ s : ℝ, |s - x| < R → Tendsto f (𝓝[up] (s : ℂ)) (𝓝 (I * h s))

theorem pair_up {f : ℂ → ℂ} {h : ℝ → ℝ} {w w' r R : ℝ} (hr : 0 < r) (hrR : r < R) (hf : Bdry f h w w' R) {x : ℝ} (hx : x ∈ uIcc w w') :
    HasDerivAt h (deriv h x) x ∧ ContinuousAt (deriv h) x ∧ ContinuousOn (oddExt fun z => (f z).re) (ball (x : ℂ) R) ∧
      ∫ z in up, oddExt (fun z => (f z).re) z * dip r (z - x) = deriv h x * mass r / 2 := by
  have hR := hr.trans hrR
  obtain ⟨G, hG, hre, c, hc⟩ := local_rep hR (hf.diff x hx) (hf.lim x hx)
  have hpt : ∀ s : ℝ, |s - x| < R → (s : ℂ) ∈ ball (x : ℂ) R := fun s hs => by
    rw [mem_ball, dist_eq, ← ofReal_sub, norm_real]; exact hs
  have hnear : ∀ᶠ s : ℝ in 𝓝 x, |s - x| < R := by
    filter_upwards [ball_mem_nhds x hR] with s hs using hs
  have hderiv : ∀ s : ℝ, |s - x| < R → HasDerivAt h (deriv G s).im s := fun s hs => by
    have h1 : HasDerivAt (fun t : ℝ => G t) (deriv G s) s := ((hG _ (hpt s hs)).differentiableAt.hasDerivAt).comp_ofReal
    have h2 : HasDerivAt (fun t : ℝ => (G t).im + c) (deriv G s).im s := by
      have := (imCLM.hasFDerivAt.comp_hasDerivAt s h1).add_const c
      simpa [Function.comp_def] using this
    refine h2.congr_of_eventuallyEq ?_
    have : ∀ᶠ t : ℝ in 𝓝 s, |t - x| < R := (isOpen_lt (by fun_prop) continuous_const).mem_nhds hs
    filter_upwards [this] with t ht using hc t ht
  have hx0 : |x - x| < R := by simpa using hR
  have hd := hderiv x hx0
  refine ⟨hd.differentiableAt.hasDerivAt, ?_, ?_, ?_⟩
  · have h1 : ContinuousAt (fun s : ℝ => (deriv G s).im) x :=
      continuous_im.continuousAt.comp ((hG.deriv _ (hpt x hx0)).continuousAt.comp continuous_ofReal.continuousAt)
    refine h1.congr ?_
    filter_upwards [hnear] with s hs using ((hderiv s hs).deriv).symm
  · exact (continuous_re.comp_continuousOn hG.continuousOn).congr fun z hz => (hre z hz).symm
  · have hz : ∀ z : ℂ, z ∉ closedBall (x : ℂ) r → dip r (z - x) = 0 := fun z hz => dip_zero hr (by simpa [dist_eq] using hz)
    have hk : Continuous fun z : ℂ => dip r (z - x) := (dip_smooth r).continuous.comp (continuous_id.sub continuous_const)
    have hco : ContinuousOn (oddExt fun z => (f z).re) (ball (x : ℂ) R) :=
      (continuous_re.comp_continuousOn hG.continuousOn).congr fun z hz => (hre z hz).symm
    have h1 := half_even (cont_of_ball hrR hco hk hz) (fun z => by
      have : conj z - (x : ℂ) = conj (z - x) := by simp
      rw [oddExt_conj, this, dip_conj, neg_mul_neg]) (fun z h => by rw [oddExt_real _ h, zero_mul])
    have h2 : ∫ z, oddExt (fun z => (f z).re) z * dip r (z - x) = ∫ z, (G z).re * dip r (z - x) := by
      refine integral_congr_ae (.of_forall fun z => ?_)
      by_cases h : z ∈ closedBall (x : ℂ) r
      · simp only; rw [hre z (closedBall_subset_ball hrR h)]
      · simp only; rw [hz z h, mul_zero, mul_zero]
    rw [h1, pair_analytic hr hrR hG] at h2
    rw [hd.deriv]
    linarith

end IGBlueprint.Lib.N79_1Foy
