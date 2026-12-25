import IGBlueprint.Lib.N76_5Lateral
import IGBlueprint.Lib.N76_5Window
import IGBlueprint.Lib.N76_5Shores
import IGBlueprint.Lib.N76_5Mark

/-!
# The bead window has positive finite mass with the expected scaling
-/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace IGBlueprint.N765

open LQGMetric

/-! ### The test function -/

/-- A bump of radius `1/4` around `c`. -/
def bmp (c w : ℂ) : ℝ := expNegInvGlue (1 / 16 - ‖w - c‖ ^ 2)

theorem contDiff_bmp (c : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (bmp c) :=
  expNegInvGlue.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))

theorem bmp_eq_zero {c w : ℂ} (h : w ∉ Metric.closedBall c (1 / 4)) : bmp c w = 0 := by
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h
  refine expNegInvGlue.zero_of_nonpos ?_
  nlinarith

theorem bmp_pos {c w : ℂ} (h : ‖w - c‖ < 1 / 4) : 0 < bmp c w := by
  refine expNegInvGlue.pos_of_pos ?_
  nlinarith [norm_nonneg (w - c)]

def lowc : ℂ := (π / 4 : ℝ) * Complex.I
def highc : ℂ := (3 * π / 4 : ℝ) * Complex.I

theorem bmp_high (w : ℂ) : bmp highc w = bmp lowc (flip w) := by
  unfold bmp
  have e : flip w - lowc = conj (w - highc) := by
    unfold flip lowc highc
    rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [e, Complex.norm_conj]

theorem flip_flip (w : ℂ) : flip (flip w) = w := by
  unfold flip
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj]
  ring

theorem closedBall_low_strip : Metric.closedBall lowc (1 / 4) ⊆ {w : ℂ | 0 < w.im ∧ w.im < π / 2} := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have h := (Complex.abs_im_le_norm (w - lowc)).trans hw
  have e : (w - lowc).im = w.im - π / 4 := by simp [lowc]
  rw [e, abs_le] at h
  have := Real.pi_gt_three
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem closedBall_high_strip : Metric.closedBall highc (1 / 4) ⊆ stripArea := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have h := (Complex.abs_im_le_norm (w - highc)).trans hw
  have e : (w - highc).im = w.im - 3 * π / 4 := by simp [highc]
  rw [e, abs_le] at h
  have := Real.pi_gt_three
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem points_strip : points quantumStrip = stripArea := by
  refine IsOpen.interior_eq ?_
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

/-- The odd test function `φ₀ − φ₀ ∘ flip`. -/
def oddTest : Test quantumStrip where
  toFun w := bmp lowc w - bmp highc w
  contDiff' := (contDiff_bmp _).sub (contDiff_bmp _)
  hasCompactSupport' := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall lowc (1 / 4)).union (isCompact_closedBall highc (1 / 4)))
      fun w hw => ?_
    rw [mem_union, not_or] at hw
    rw [bmp_eq_zero hw.1, bmp_eq_zero hw.2, sub_zero]
  tsupport_subset' := by
    refine (closure_minimal (t := Metric.closedBall lowc (1 / 4) ∪ Metric.closedBall highc (1 / 4))
      (fun w hw => ?_) (Metric.isClosed_closedBall.union Metric.isClosed_closedBall)).trans ?_
    · by_contra h
      rw [mem_union, not_or] at h
      refine hw ?_
      change bmp lowc w - bmp highc w = 0
      rw [bmp_eq_zero h.1, bmp_eq_zero h.2, sub_zero]
    · change _ ⊆ points quantumStrip
      rw [points_strip]
      refine union_subset (fun w hw => ?_) closedBall_high_strip
      have := closedBall_low_strip hw
      exact ⟨this.1, this.2.trans (by linarith [Real.pi_pos])⟩

theorem oddTest_apply (w : ℂ) : oddTest w = bmp lowc w - bmp highc w := rfl

theorem oddTest_flip (w : ℂ) : oddTest (flip w) = -oddTest w := by
  rw [oddTest_apply, oddTest_apply, bmp_high, bmp_high, flip_flip]
  ring

/-! ### The shift -/

/-- The potential of the odd test function. -/
def psiShift : ℂ → ℝ := pot oddTest

theorem continuous_psiShift : Continuous psiShift :=
  continuous_pot oddTest.continuous oddTest.hasCompactSupport

theorem kernel_flip_lt {x : ℝ} {w : ℂ} (h0 : 0 < w.im) (h1 : w.im < π / 2) (hx : x ≠ w.re) :
    lateralKernel π false x (flip w) < lateralKernel π false x w := by
  set r := Real.exp (-|x - w.re|) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (abs_pos.2 (sub_ne_zero.2 hx)))
  set c := cis w.im with hc
  have hcre : c.re = Real.cos w.im := by rw [hc]; unfold cis; rw [Complex.exp_ofReal_mul_I_re]
  have hcim : c.im = Real.sin w.im := by rw [hc]; unfold cis; rw [Complex.exp_ofReal_mul_I_im]
  have hcos : 0 < Real.cos w.im := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hK : ∀ v : ℂ, v.re = w.re → lateralKernel π false x v
      = -Real.log ‖1 - (r : ℂ) * cis (-v.im)‖ - Real.log ‖1 - (r : ℂ) * cis v.im‖ := by
    intro v hv
    rw [lateralKernel_eq]
    unfold logKer
    have e1 : ((x : ℂ) - v).re = x - w.re := by simp [hv]
    have e2 : ((x : ℂ) - v).im = -v.im := by simp
    have e3 : ((x : ℂ) - conj v).re = x - w.re := by simp [hv]
    have e4 : ((x : ℂ) - conj v).im = v.im := by simp
    rw [e1, e2, e3, e4, ← hr]
    ring
  have hconj : ∀ y : ℝ, ‖1 - (r : ℂ) * cis (-y)‖ = ‖1 - (r : ℂ) * cis y‖ := by
    intro y
    have e : 1 - (r : ℂ) * cis (-y) = conj (1 - (r : ℂ) * cis y) := by
      unfold cis
      rw [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring_nf
    rw [e, Complex.norm_conj]
  have hfim : (flip w).im = π - w.im := by simp [flip]; ring
  have hfre : (flip w).re = w.re := by simp [flip]
  have hpi : cis (π - w.im) = -conj c := by
    rw [hc]
    unfold cis
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    rw [sub_mul, sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg]
    ring
  have hplus : ‖1 - (r : ℂ) * cis (π - w.im)‖ = ‖1 + (r : ℂ) * c‖ := by
    rw [hpi, ← Complex.norm_conj (1 + (r : ℂ) * c)]
    congr 1
    rw [map_add, map_one, map_mul, Complex.conj_ofReal]
    ring
  rw [hK _ hfre, hK _ rfl, hfim, hconj, hconj, hplus, ← hc]
  have hsq : ‖1 - (r : ℂ) * c‖ ^ 2 < ‖1 + (r : ℂ) * c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rw [hcre, hcim]
    nlinarith [mul_pos hr0 hcos]
  have hlt := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  have hpos : 0 < ‖1 - (r : ℂ) * c‖ := by
    have h := (norm_one_sub_bounds r w.im hr0.le hr1.le).1
    rw [← hc] at h
    linarith
  have := Real.log_lt_log hpos hlt
  linarith

theorem psiShift_pos (x : ℝ) : 0 < psiShift x := by
  set F : ℂ → ℝ := fun w =>
    (lateralKernel π false x w - lateralKernel π false x (flip w)) * bmp lowc w with hF
  have hbc : Continuous (bmp lowc) := (contDiff_bmp lowc).continuous
  have hbs : HasCompactSupport (bmp lowc) :=
    HasCompactSupport.intro (isCompact_closedBall lowc (1 / 4)) fun w hw => bmp_eq_zero hw
  have i1 : Integrable fun w => lateralKernel π false x w * bmp lowc w :=
    integrable_kernel_mul hbc hbs x
  have hbs' : HasCompactSupport (bmp highc) :=
    HasCompactSupport.intro (isCompact_closedBall highc (1 / 4)) fun w hw => bmp_eq_zero hw
  have i2 : Integrable fun w => lateralKernel π false x w * bmp highc w :=
    integrable_kernel_mul (contDiff_bmp highc).continuous hbs' x
  have e2 : (∫ w, lateralKernel π false x w * bmp highc w)
      = ∫ w, lateralKernel π false x (flip w) * bmp lowc w := by
    rw [← measurePreserving_flip.integral_comp measurableEmbedding_flip
      (fun w => lateralKernel π false x (flip w) * bmp lowc w)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    change lateralKernel π false x w * bmp highc w
      = lateralKernel π false x (flip (flip w)) * bmp lowc (flip w)
    rw [flip_flip, bmp_high]
  have i3 : Integrable fun w => lateralKernel π false x (flip w) * bmp lowc w := by
    have h := (measurePreserving_flip.integrable_comp_emb measurableEmbedding_flip).2 i2
    refine h.congr (Eventually.of_forall fun w => ?_)
    change lateralKernel π false x (flip w) * bmp highc (flip w) = _
    rw [bmp_high, flip_flip]
  have hFi : Integrable F := (i1.sub i3).congr
    (Eventually.of_forall fun w => (sub_mul _ _ _).symm)
  have e : psiShift x = ∫ w, F w := by
    unfold psiShift pot
    simp_rw [oddTest_apply, mul_sub]
    rw [integral_sub i1 i2, e2, ← integral_sub i1 i3]
    exact integral_congr_ae (Eventually.of_forall fun w => (sub_mul _ _ _).symm)
  have hae : ∀ᵐ w : ℂ, x ≠ w.re := by
    have h0 : ∀ᵐ p : ℝ × ℝ, x ≠ p.1 := by
      rw [Measure.volume_eq_prod]
      refine Measure.quasiMeasurePreserving_fst.ae ?_
      filter_upwards [Measure.ae_ne volume x] with y hy using hy.symm
    exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h0
  have hF0 : 0 ≤ᵐ[volume] F := by
    filter_upwards [hae] with w hw
    change 0 ≤ F w
    by_cases h : w ∈ Metric.closedBall lowc (1 / 4)
    · have hs := closedBall_low_strip h
      exact mul_nonneg (sub_nonneg.2 (kernel_flip_lt hs.1 hs.2 hw).le) (expNegInvGlue.nonneg _)
    · simp [hF, bmp_eq_zero h]
  rw [e, integral_pos_iff_support_of_nonneg_ae hF0 hFi]
  have hsub : Metric.ball lowc (1 / 4) \ {w | x = w.re} ⊆ Function.support F := by
    intro w hw
    have h1 : ‖w - lowc‖ < 1 / 4 := by simpa [dist_eq_norm] using hw.1
    have hs := closedBall_low_strip (Metric.ball_subset_closedBall hw.1)
    exact (mul_pos (sub_pos.2 (kernel_flip_lt hs.1 hs.2 hw.2)) (bmp_pos h1)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  have h0 : volume {w : ℂ | x = w.re} = 0 := by
    have := ae_iff.1 hae
    simpa only [ne_eq, not_not] using this
  rw [measure_sdiff_null h0]
  exact Metric.measure_ball_pos volume lowc (by norm_num)

theorem psiShift_top (y : ℝ) : psiShift (π * Complex.I - y) = -psiShift ((-y : ℝ) : ℂ) := by
  have e : (π : ℂ) * Complex.I - y = flip ((-y : ℝ) : ℂ) := by
    unfold flip
    rw [Complex.conj_ofReal]
    push_cast
    ring
  rw [e]
  exact pot_flip oddTest_flip _

theorem psiShift_bounded : ∃ B : ℝ, ∀ x : ℝ, psiShift x ≤ B := by
  set C := Real.log 2 + |Real.log (1 - Real.exp (-1))| with hC
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  have hker : ∀ u : ℂ, 1 ≤ |u.re| → |logKer u| ≤ C := by
    intro u hu
    have hr : Real.exp (-|u.re|) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have hr1 : Real.exp (-|u.re|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg u.re])
    have hb := norm_one_sub_bounds _ u.im (Real.exp_nonneg (-|u.re|)) hr1
    have hlow : 1 - Real.exp (-1) ≤ ‖1 - (Real.exp (-|u.re|) : ℂ) * cis u.im‖ :=
      le_trans (by linarith) hb.1
    have h2 := Real.log_le_log h1e hlow
    have h3 := Real.log_le_log (h1e.trans_le hlow) hb.2
    have h4 := neg_abs_le (Real.log (1 - Real.exp (-1)))
    have h5 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    unfold logKer
    rw [abs_neg, abs_le]
    have h6 := abs_nonneg (Real.log (1 - Real.exp (-1)))
    exact ⟨by linarith, by linarith⟩
  have hi : Integrable fun w => |oddTest w| :=
    (oddTest.continuous.integrable_of_hasCompactSupport oddTest.hasCompactSupport).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (continuous_psiShift.comp Complex.continuous_ofReal).continuousOn
  refine ⟨max M (2 * C * ∫ w, |oddTest w|), fun x => ?_⟩
  by_cases hx : x ∈ Icc (-2 : ℝ) 2
  · exact (le_abs_self _).trans ((hM x hx).trans (le_max_left _ _))
  refine le_trans ?_ (le_max_right _ _)
  have hx2 : 2 < |x| := by
    by_contra h
    exact hx (abs_le.1 (not_lt.1 h))
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hw : oddTest w = 0
  · simp [hw]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hwre : |w.re| ≤ 1 / 4 := by
    have h : w ∈ Metric.closedBall lowc (1 / 4) ∨ w ∈ Metric.closedBall highc (1 / 4) := by
      by_contra h
      rw [not_or] at h
      exact hw (by rw [oddTest_apply, bmp_eq_zero h.1, bmp_eq_zero h.2, sub_zero])
    rcases h with h | h
    · rw [Metric.mem_closedBall, dist_eq_norm] at h
      have e : (w - lowc).re = w.re := by simp [lowc]
      exact e ▸ (Complex.abs_re_le_norm _).trans h
    · rw [Metric.mem_closedBall, dist_eq_norm] at h
      have e : (w - highc).re = w.re := by simp [highc]
      exact e ▸ (Complex.abs_re_le_norm _).trans h
  have hfar : ∀ v : ℂ, v.re = w.re → 1 ≤ |((x : ℂ) - v).re| := by
    intro v hv
    have e : ((x : ℂ) - v).re = x - w.re := by simp [hv]
    rw [e]
    have := abs_sub_abs_le_abs_sub x w.re
    linarith
  rw [lateralKernel_eq, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hker _ (hfar w rfl))
    (hker _ (hfar (conj w) (Complex.conj_re w))))

/-! ### The window -/

theorem uncentered_eq_add {x : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)} (h1 : x.1 0 = 0) (h2 : x.2 0 = 0)
    (g : Fld quantumStrip) (c : ℝ) :
    uncenteredDisk (x, g, c) = uncenteredDisk (x, g, 0) + regular quantumStrip (fun _ => c) := by
  set P : ℂ → ℝ := fun u => if 0 ≤ u.re then x.1 u.re.toNNReal else x.2 (-u.re).toNNReal with hP
  have hPc : Continuous P := by
    have e : P = fun u => x.1 u.re.toNNReal + x.2 (-u.re).toNNReal := by
      funext u
      simp only [hP]
      split_ifs with h
      · rw [Real.toNNReal_of_nonpos (neg_nonpos.2 h), h2, add_zero]
      · rw [Real.toNNReal_of_nonpos (not_le.1 h).le, h1, zero_add]
    rw [e]
    exact (x.1.continuous.comp (continuous_real_toNNReal.comp Complex.continuous_re)).add
      (x.2.continuous.comp (continuous_real_toNNReal.comp Complex.continuous_re.neg))
  change g + regular quantumStrip (fun u => c - P u)
    = g + regular quantumStrip (fun u => 0 - P u) + regular quantumStrip (fun _ => c)
  rw [add_assoc]
  congr 1
  refine DFunLike.ext _ _ fun φ => ?_
  change _ = regular quantumStrip (fun u => 0 - P u) φ + regular quantumStrip (fun _ => c) φ
  have hc : ∀ f : ℂ → ℝ, Continuous f → regular quantumStrip f φ = ∫ z, f z * φ z :=
    fun f hf => Lib.N25_2.regular_apply (hf.locallyIntegrable.locallyIntegrableOn _) φ
  rw [hc (fun u => c - P u) (continuous_const.sub hPc),
    hc (fun u => 0 - P u) (continuous_const.sub hPc), hc (fun _ => c) continuous_const]
  have i : ∀ f : ℂ → ℝ, Continuous f → Integrable fun z => f z * φ z := fun f hf =>
    (hf.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have i1 := i (fun u => 0 - P u) (continuous_const.sub hPc)
  have i2 := i (fun _ => c) continuous_const
  rw [← integral_add i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change (c - P z) * φ z = (0 - P z) * φ z + c * φ z
  ring

theorem shorePsi_const (c : ℝ) (s : Side) : shorePsi (fun _ => c) s = fun _ => c := by
  funext z; unfold shorePsi; split_ifs <;> rfl

theorem shorePsi_smul (s : ℝ) (ψ : ℂ → ℝ) (side : Side) (z : ℂ) :
    shorePsi (s • ψ) side z = s * shorePsi ψ side z := by
  unfold shorePsi; split_ifs <;> rfl

theorem weight_const_univ {γ c : ℝ} (ν : Measure ℝ) :
    (weight ν fun _ => Real.exp (γ * c / 2)) univ
      = ENNReal.ofReal (Real.exp (γ * c / 2)) * ν univ := by
  unfold weight
  rw [withDensity_apply _ .univ, setLIntegral_const]

/-- A shape whose shores carry finite non-zero measures. -/
def ShoreShape (γ : ℝ) (k : Fld quantumStrip) : Prop :=
  ∀ s, ∃ ν : Measure ℝ, ShoreGood γ (stripShore k s) ν ∧ ν univ ≠ 0 ∧ ν univ ≠ ⊤

theorem shoreShape_of_readings {γ : ℝ} {k : Fld quantumStrip} (h : StripReadings γ k) :
    ShoreShape γ k := fun s =>
  ⟨_, shoreGood_of_readings h s, (h.2.2.2.2 s).2.2.2.1.ne', (h.2.2.2.2 s).2.2.2.2.ne⟩

theorem beadLen_add_const {γ : ℝ} {k : Fld quantumStrip} (h : ShoreShape γ k) (s : Side)
    (c : ℝ) : beadLen γ s (k + regular quantumStrip (fun _ => c))
      = ENNReal.ofReal (Real.exp (γ * c / 2)) * beadLen γ s k := by
  obtain ⟨ν, hν, -, -⟩ := h s
  have h1 := shoreGood_shore_add (ψ := fun _ => c) continuous_const hν
  rw [shorePsi_const] at h1
  rw [beadLen_of_shoreGood h1, beadLen_of_shoreGood hν, weight_const_univ]

theorem shoreShape_add_const {γ : ℝ} {k : Fld quantumStrip} (h : ShoreShape γ k) (c : ℝ) :
    ShoreShape γ (k + regular quantumStrip (fun _ => c)) := by
  intro s
  obtain ⟨ν, hν, h0, ht⟩ := h s
  have h1 := shoreGood_shore_add (ψ := fun _ => c) continuous_const hν
  rw [shorePsi_const] at h1
  refine ⟨_, h1, ?_, ?_⟩
  · rw [weight_const_univ]
    exact mul_ne_zero (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' h0
  · rw [weight_const_univ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht

/-- The positive mass of the good ratios, by shifting the lateral field. -/
theorem ratio_pos {γ : ℝ} (hγ : 0 < γ) {X : Measure (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ))}
    [IsProbabilityMeasure X] {G : Measure (Fld quantumStrip)}
    (hG : LateralLaw quantumStrip π false G)
    (sh : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × Fld quantumStrip → Fld quantumStrip) (hsh : Measurable sh)
    (hadd : ∀ x g (f : Fld quantumStrip), sh (x, g + f) = sh (x, g) + f)
    (hgood : ∀ᵐ p ∂X.prod G, ShoreShape γ (sh p)) :
    (X.prod G) {p | 0 < (beadLen γ .left (sh p)).toReal ∧ 0 < (beadLen γ .right (sh p)).toReal ∧
      (beadLen γ .left (sh p)).toReal / (beadLen γ .right (sh p)).toReal
        ∈ Ioo (4 / 9) (5 / 8)} ≠ 0 := by
  have := hG.1
  intro h0
  set R : Set ((C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × Fld quantumStrip) :=
    {p | (beadLen γ .left (sh p)).toReal / (beadLen γ .right (sh p)).toReal
      ∈ Ioo (4 / 9) (5 / 8)} with hR
  have hRm : MeasurableSet R :=
    (((measurable_beadLen γ .left).comp hsh).ennreal_toReal.div
      ((measurable_beadLen γ .right).comp hsh).ennreal_toReal) measurableSet_Ioo
  have hR0 : (X.prod G) R = 0 := by
    rw [measure_eq_zero_iff_ae_notMem] at h0 ⊢
    filter_upwards [h0, hgood] with p hp hg hpR
    refine hp ⟨?_, ?_, hpR⟩
    · obtain ⟨ν, hν, h1, h2⟩ := hg .left
      rw [beadLen_of_shoreGood hν]; exact ENNReal.toReal_pos h1 h2
    · obtain ⟨ν, hν, h1, h2⟩ := hg .right
      rw [beadLen_of_shoreGood hν]; exact ENNReal.toReal_pos h1 h2
  have hfib : ∀ᵐ x ∂X, G (Prod.mk x ⁻¹' R) = 0 := Measure.measure_prod_null hRm |>.1 hR0
  have hshift : ∀ s : ℝ, ∀ᵐ p ∂X.prod G,
      (p.1, p.2 + regular quantumStrip (s • psiShift)) ∉ R := by
    intro s
    set T : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × Fld quantumStrip →
        (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × Fld quantumStrip :=
      fun p => (p.1, p.2 + regular quantumStrip (s • psiShift)) with hT
    have hTm : Measurable T :=
      measurable_fst.prodMk ((Lib.N25_2.measurable_add_fld _).comp measurable_snd)
    have h1 : (X.prod G) (T ⁻¹' R) = 0 := by
      refine (Measure.measure_prod_null (hTm hRm)).2 ?_
      filter_upwards [hfib] with x hx
      exact measure_shift_pot_eq_zero hG oddTest s (measurable_prodMk_left hRm) hx
    exact measure_eq_zero_iff_ae_notMem.1 h1
  have hall : ∀ᵐ p ∂X.prod G, ∀ s : ℚ,
      (p.1, p.2 + regular quantumStrip ((s : ℝ) • psiShift)) ∉ R :=
    ae_all_iff.2 fun s => hshift s
  obtain ⟨p, hp, hg⟩ := (hall.and hgood).exists
  obtain ⟨νl, hl, hl0, hlt⟩ := hg .left
  obtain ⟨νr, hr, hr0, hrt⟩ := hg .right
  have : IsFiniteMeasure νl := ⟨hlt.lt_top⟩
  have : IsFiniteMeasure νr := ⟨hrt.lt_top⟩
  obtain ⟨B, hB⟩ := psiShift_bounded
  have hψm : Measurable fun y : ℝ => γ / 2 * psiShift y :=
    (continuous_psiShift.comp Complex.continuous_ofReal).measurable.const_mul _
  have hψm' : Measurable fun y : ℝ => γ / 2 * psiShift ((-y : ℝ) : ℂ) :=
    hψm.comp measurable_neg
  obtain ⟨s, hs⟩ := exists_rat_ratio νr νl (f := fun y => γ / 2 * psiShift y)
    (g := fun y => γ / 2 * psiShift ((-y : ℝ) : ℂ)) (B := γ / 2 * B) (p := 8 / 5) (q := 9 / 4)
    (fun h => hr0 (by simp [h])) (fun h => hl0 (by simp [h])) hψm hψm'
    (fun y => mul_pos (by linarith) (psiShift_pos _))
    (fun y => mul_pos (by linarith) (psiShift_pos _))
    (fun y => mul_le_mul_of_nonneg_left (hB _) (by linarith))
    (fun y => mul_le_mul_of_nonneg_left (hB _) (by linarith)) (by norm_num) (by norm_num)
  refine hp s ?_
  have hψ : Continuous ((s : ℝ) • psiShift) := continuous_psiShift.const_smul _
  have hlen : ∀ (side : Side) (ν : Measure ℝ) [IsFiniteMeasure ν],
      ShoreGood γ (stripShore (sh p) side) ν → ∀ e : ℝ → ℝ, Continuous e →
      (∀ y : ℝ, γ * shorePsi ((s : ℝ) • psiShift) side y / 2 = e y) →
      (∃ M, ∀ y, e y ≤ M) →
      (beadLen γ side (sh (p.1, p.2 + regular quantumStrip ((s : ℝ) • psiShift)))).toReal
        = ∫ y, Real.exp (e y) ∂ν := by
    intro side ν _ hν e he heq ⟨M, hM⟩
    have h1 := shoreGood_shore_add hψ hν
    rw [hadd, beadLen_of_shoreGood h1]
    unfold weight
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    simp_rw [heq]
    have hi : Integrable (fun y => Real.exp (e y)) ν := by
      refine Integrable.of_bound (Real.continuous_exp.comp he).aestronglyMeasurable
        (Real.exp M) (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.2 (hM y)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y => (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun y => (Real.exp_pos _).le)]
  have hR' : (beadLen γ .right (sh (p.1, p.2 + regular quantumStrip ((s : ℝ) • psiShift)))).toReal
      = ∫ y, Real.exp ((s : ℝ) * (γ / 2 * psiShift y)) ∂νr := by
    refine hlen .right νr hr (fun y => (s : ℝ) * (γ / 2 * psiShift y))
      (continuous_const.mul (continuous_const.mul
        (continuous_psiShift.comp Complex.continuous_ofReal))) (fun y => ?_)
      ⟨|(s : ℝ)| * (γ / 2 * B), fun y => ?_⟩
    · rw [shorePsi_smul]
      unfold shorePsi
      rw [if_neg (by decide)]
      ring
    · refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_pos (mul_pos (by linarith : 0 < γ / 2) (psiShift_pos _))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB _) (by linarith))
        (abs_nonneg _)
  have hL' : (beadLen γ .left (sh (p.1, p.2 + regular quantumStrip ((s : ℝ) • psiShift)))).toReal
      = ∫ y, Real.exp (-(s : ℝ) * (γ / 2 * psiShift ((-y : ℝ) : ℂ))) ∂νl := by
    refine hlen .left νl hl (fun y => -(s : ℝ) * (γ / 2 * psiShift ((-y : ℝ) : ℂ)))
      (continuous_const.mul (continuous_const.mul (continuous_psiShift.comp
        (Complex.continuous_ofReal.comp continuous_neg)))) (fun y => ?_)
      ⟨|(s : ℝ)| * (γ / 2 * B), fun y => ?_⟩
    · rw [shorePsi_smul]
      unfold shorePsi
      rw [if_pos rfl, psiShift_top]
      ring
    · refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_neg,
        abs_of_pos (mul_pos (by linarith : 0 < γ / 2) (psiShift_pos _))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB _) (by linarith))
        (abs_nonneg _)
  change (beadLen γ .left (sh (p.1, p.2 + regular quantumStrip ((s : ℝ) • psiShift)))).toReal
    / (beadLen γ .right (sh (p.1, p.2 + regular quantumStrip ((s : ℝ) • psiShift)))).toReal
      ∈ Ioo (4 / 9) (5 / 8)
  rw [hL', hR']
  have hpos : (0 : ℝ) < 8 / 5 := by norm_num
  have h1 := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 9 / 4) (hpos.trans hs.1)).2 hs.2
  have h2 := (inv_lt_inv₀ (hpos.trans hs.1) hpos).2 hs.1
  simp only [inv_div] at h1 h2
  exact ⟨h1, h2⟩

/-- **The bead window**: positive finite mass, scaling like `δ^(2W/γ²−1)`. -/
theorem beadWindow_of {γ W : ℝ} (hγ : 0 < γ) (hdisk : DiskReadings γ W) : BeadWindow γ W := by
  intro N hN hfin
  obtain ⟨X, G, hX, hG, e⟩ := hN
  have hXp := hX.1
  have hGp := hG.1
  set m := γ / 2 - W / γ with hm
  set w := weight volume (fun c : ℝ => γ / 2 * Real.exp (-m * c)) with hw
  have : SFinite w := by rw [hw]; unfold weight; infer_instance
  set sh : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × Fld quantumStrip → Fld quantumStrip :=
    fun p => uncenteredDisk (p.1, p.2, 0) with hshd
  have hsh : Measurable sh :=
    hdisk.1.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  set a := fun p => (beadLen γ .left (sh p)).toReal with had
  set b := fun p => (beadLen γ .right (sh p)).toReal with hbd
  have ha : Measurable a := ((measurable_beadLen γ .left).comp hsh).ennreal_toReal
  have hb : Measurable b := ((measurable_beadLen γ .right).comp hsh).ennreal_toReal
  set μ := (X.prod X).prod G with hμ
  have hmp : MeasurePreserving MeasurableEquiv.prodAssoc (μ.prod w) (diskSamples γ W X G) :=
    measurePreserving_prodAssoc (X.prod X) G w
  have h0X : ∀ᵐ x ∂X.prod X, x.1 0 = 0 ∧ x.2 0 = 0 := by
    have h : ∀ᵐ y ∂X, y 0 = 0 := hX.2.1.mono fun y hy => hy.2.1
    exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  have h0 : ∀ᵐ q ∂μ.prod w, q.1.1.1 0 = 0 ∧ q.1.1.2 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae h0X)
  have hSR : ∀ᵐ q ∂μ.prod w, StripReadings γ (uncenteredDisk (q.1.1, q.1.2, q.2)) :=
    hmp.quasiMeasurePreserving.ae (hdisk.2.2.1 X G hX hG)
  have hw0 : w ≠ 0 := by
    intro h
    have h1 : w (Ioo 0 1) = 0 := by rw [h]; rfl
    rw [hw] at h1
    unfold weight at h1
    rw [withDensity_apply_eq_zero (by fun_prop)] at h1
    have e1 : {c : ℝ | ENNReal.ofReal (γ / 2 * Real.exp (-m * c)) ≠ 0} ∩ Ioo 0 1 = Ioo 0 1 :=
      inter_eq_right.2 fun c _ => (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [e1, Real.volume_Ioo] at h1
    norm_num at h1
  have : NeZero w := ⟨hw0⟩
  have hgood : ∀ᵐ p ∂μ, ShoreShape γ (sh p) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (h0.and hSR)] with p hp
    obtain ⟨c, ⟨h1, h2⟩, hr⟩ := hp.exists
    have h3 := shoreShape_add_const (shoreShape_of_readings hr) (-c)
    have e2 : uncenteredDisk (p.1, p.2, c) + regular quantumStrip (fun _ => -c) = sh p := by
      rw [uncentered_eq_add h1 h2 p.2 c, add_assoc]
      have e3 : regular quantumStrip (fun _ => c) + regular quantumStrip (fun _ => -c) = 0 := by
        refine DFunLike.ext _ _ fun φ => ?_
        change regular quantumStrip (fun _ => c) φ + regular quantumStrip (fun _ => -c) φ = 0
        rw [Lib.N25_2.regular_apply (locallyIntegrable_const _ |>.locallyIntegrableOn _),
          Lib.N25_2.regular_apply (locallyIntegrable_const _ |>.locallyIntegrableOn _)]
        simp_rw [neg_mul]
        rw [integral_neg, add_neg_cancel]
      rw [e3, add_zero]
    rwa [e2] at h3
  have hlen : ∀ᵐ q ∂μ.prod w, ∀ s,
      (beadLen γ s (centerDiskAtMedian γ (uncenteredDisk (q.1.1, q.1.2, q.2)))).toReal
        = Real.exp (γ * q.2 / 2) * (beadLen γ s (sh q.1)).toReal := by
    filter_upwards [h0, hSR, Measure.quasiMeasurePreserving_fst.ae hgood] with q hq hr hg s
    rw [beadLen_center hr, uncentered_eq_add hq.1 hq.2,
      show uncenteredDisk (q.1.1, q.1.2, 0) = sh q.1 from rfl, beadLen_add_const hg,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hwin : ∀ δ : ℝ, N (beadWindow γ δ) = (μ.prod w) (windowSet γ a b δ) := by
    intro δ
    have hmeas : Measurable (centerDiskAtMedian γ ∘ uncenteredDisk) := hdisk.2.1.comp hdisk.1
    rw [e, Measure.map_apply hmeas (measurableSet_beadWindow γ δ),
      ← hmp.measure_preimage (hmeas (measurableSet_beadWindow γ δ)).nullMeasurableSet]
    refine measure_congr ?_
    filter_upwards [hlen] with q hq
    have h1 := hq .left
    have h2 := hq .right
    refine propext ?_
    change (_ ∈ Ioo (4 : ℝ) 5 ∧ _ ∈ Ioo (8 : ℝ) 9) ↔ (_ ∈ Ioo (4 : ℝ) 5 ∧ _ ∈ Ioo (8 : ℝ) 9)
    change (beadLen γ .left (centerDiskAtMedian γ (uncenteredDisk (q.1.1, q.1.2, q.2)))).toReal / δ
        ∈ Ioo (4 : ℝ) 5 ∧
      (beadLen γ .right (centerDiskAtMedian γ (uncenteredDisk (q.1.1, q.1.2, q.2)))).toReal / δ
        ∈ Ioo (8 : ℝ) 9 ↔ _
    rw [h1, h2]
  have hfin1 : (μ.prod w) (windowSet γ a b 1) ≠ ⊤ := by
    rw [← hwin]
    refine (lt_of_le_of_lt (measure_mono fun f hf => ?_) (hfin .left 4 (by norm_num))).ne
    have h1 := hf.1.1
    rw [div_one] at h1
    have h2 : beadLen γ .left f ≠ ⊤ := fun h => by
      rw [h, ENNReal.toReal_top] at h1; norm_num at h1
    change 4 < beadLen γ .left f
    rw [← ENNReal.ofReal_toReal h2, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h1
  have hpos1 : (μ.prod w) (windowSet γ a b 1) ≠ 0 := by
    have hadd : ∀ x g (f : Fld quantumStrip), sh (x, g + f) = sh (x, g) + f := by
      intro x g f
      simp only [hshd, uncenteredDisk]
      abel
    exact window_pos μ hγ ha hb (ratio_pos hγ hG sh hsh hadd hgood)
  refine ⟨((μ.prod w) (windowSet γ a b 1)).toReal, ENNReal.toReal_pos hpos1 hfin1, fun δ hδ => ?_⟩
  have hexp : -(2 * m / γ) = 2 * W / γ ^ 2 - 1 := by
    rw [hm]; field_simp; ring
  rw [hwin, window_scaling μ hγ ha hb hδ, hexp,
    ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), ENNReal.ofReal_toReal hfin1]

/-- Step (5) without the premise about the window. -/
theorem markProbability_of_disk
    (hdisk : ∀ γ W, γ ∈ Ioo (0 : ℝ) 2 → W ∈ Ioo (0 : ℝ) (γ ^ 2 / 2) → DiskReadings γ W)
    (hLib : LibraryPoisson) : MarkProbability :=
  markProbability_of hdisk (fun γ W hγ hW => beadWindow_of hγ.1 (hdisk γ W hγ hW)) hLib

end IGBlueprint.N765
