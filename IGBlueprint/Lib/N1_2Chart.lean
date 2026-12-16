import IGBlueprint.Lib.N1_2Restart

/-!
# Clause 1 of node 1.2: the slit chart

For `y ≥ 0` the map `slitF y : w ↦ √(w - y)·√(w + y)` (product of the square roots with
nonnegative real and imaginary parts) is continuous on `ℂ`, proper, holomorphic on `H`, and maps
`H` bijectively onto `H` minus the segment `(0, i y]`. On the sphere it fixes the pole, sends `0`
to `i y`, the ray `i [0, ∞)` onto `i [y, ∞)`, and the real ray `[y, ∞)` onto `[0, ∞)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N1_2

open IGBlueprint

/-! ### The closed-first-quadrant square root -/

/-- The square root of `ζ` with nonnegative real and imaginary parts (for `0 ≤ ζ.im`). -/
def rootQ (ζ : ℂ) : ℂ :=
  (Real.sqrt ((‖ζ‖ + ζ.re) / 2) : ℂ) + (Real.sqrt ((‖ζ‖ - ζ.re) / 2) : ℂ) * Complex.I

theorem rootQ_re (ζ : ℂ) : (rootQ ζ).re = Real.sqrt ((‖ζ‖ + ζ.re) / 2) := by simp [rootQ]

theorem rootQ_im (ζ : ℂ) : (rootQ ζ).im = Real.sqrt ((‖ζ‖ - ζ.re) / 2) := by simp [rootQ]

theorem rootQ_re_nonneg (ζ : ℂ) : 0 ≤ (rootQ ζ).re := by
  rw [rootQ_re]; exact Real.sqrt_nonneg _

theorem rootQ_im_nonneg (ζ : ℂ) : 0 ≤ (rootQ ζ).im := by
  rw [rootQ_im]; exact Real.sqrt_nonneg _

theorem rootQ_re_pos {ζ : ℂ} (h : ζ.im ≠ 0) : 0 < (rootQ ζ).re := by
  rw [rootQ_re]
  have h1 := Complex.abs_re_lt_norm.2 h
  have h2 := neg_abs_le ζ.re
  exact Real.sqrt_pos.2 (by linarith)

theorem rootQ_im_pos {ζ : ℂ} (h : ζ.im ≠ 0) : 0 < (rootQ ζ).im := by
  rw [rootQ_im]
  have h1 := Complex.abs_re_lt_norm.2 h
  have h2 := le_abs_self ζ.re
  exact Real.sqrt_pos.2 (by linarith)

theorem rootQ_sq {ζ : ℂ} (hζ : 0 ≤ ζ.im) : rootQ ζ ^ 2 = ζ := by
  have h1 := Complex.abs_re_le_norm ζ
  have hA : 0 ≤ (‖ζ‖ + ζ.re) / 2 := by have := neg_abs_le ζ.re; linarith
  have hB : 0 ≤ (‖ζ‖ - ζ.re) / 2 := by have := le_abs_self ζ.re; linarith
  have hn := Complex.sq_norm_sub_sq_re ζ
  have hAB : Real.sqrt ((‖ζ‖ + ζ.re) / 2) * Real.sqrt ((‖ζ‖ - ζ.re) / 2) = ζ.im / 2 := by
    rw [← Real.sqrt_mul hA, show (‖ζ‖ + ζ.re) / 2 * ((‖ζ‖ - ζ.re) / 2) = (ζ.im / 2) ^ 2 by
      linear_combination hn / 4, Real.sqrt_sq (by linarith)]
  apply Complex.ext
  · rw [pow_two, Complex.mul_re, rootQ_re, rootQ_im, Real.mul_self_sqrt hA,
      Real.mul_self_sqrt hB]
    ring
  · rw [pow_two, Complex.mul_im, rootQ_re, rootQ_im]
    linear_combination 2 * hAB

theorem continuous_rootQ : Continuous rootQ := by
  unfold rootQ
  exact (Complex.continuous_ofReal.comp ((continuous_norm.add Complex.continuous_re).div_const
    2).sqrt).add ((Complex.continuous_ofReal.comp ((continuous_norm.sub
      Complex.continuous_re).div_const 2).sqrt).mul continuous_const)

theorem norm_rootQ (ζ : ℂ) : ‖rootQ ζ‖ = Real.sqrt ‖ζ‖ := by
  have h1 := Complex.abs_re_le_norm ζ
  have hA : 0 ≤ (‖ζ‖ + ζ.re) / 2 := by have := neg_abs_le ζ.re; linarith
  have hB : 0 ≤ (‖ζ‖ - ζ.re) / 2 := by have := le_abs_self ζ.re; linarith
  rw [← Real.sqrt_sq (norm_nonneg (rootQ ζ)), Complex.sq_norm, Complex.normSq_apply, rootQ_re,
    rootQ_im, Real.mul_self_sqrt hA, Real.mul_self_sqrt hB]
  congr 1
  ring

theorem rootQ_ofReal {r : ℝ} (hr : 0 ≤ r) : rootQ r = (Real.sqrt r : ℂ) := by
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  apply Complex.ext
  · rw [rootQ_re, hn, Complex.ofReal_re, Complex.ofReal_re, add_self_div_two]
  · rw [rootQ_im, hn, Complex.ofReal_re, Complex.ofReal_im, sub_self, zero_div, Real.sqrt_zero]

/-- Uniqueness of square roots in the closed upper half plane. -/
theorem eq_of_sq_eq_of_im {p q : ℂ} (hp : 0 ≤ p.im) (hq : 0 < q.im) (h : p ^ 2 = q ^ 2) :
    p = q := by
  have hpq : (p - q) * (p + q) = 0 := by linear_combination h
  rcases mul_eq_zero.1 hpq with h1 | h1
  · exact sub_eq_zero.1 h1
  · have h2 := congrArg Complex.im h1
    rw [Complex.add_im, Complex.zero_im] at h2
    linarith

theorem im_eq_zero_of_sq {w : ℂ} (hi : (w ^ 2).im = 0) (hr : 0 ≤ (w ^ 2).re) : w.im = 0 := by
  rw [pow_two, Complex.mul_im] at hi
  rw [pow_two, Complex.mul_re] at hr
  by_contra hne
  have h1 : w.re * w.im = 0 := by linear_combination hi / 2
  have h2 : w.re = 0 := (mul_eq_zero.1 h1).resolve_right hne
  have h3 : 0 < w.im * w.im := mul_self_pos.2 hne
  rw [h2] at hr
  linarith

theorem hasDerivAt_rootQ {ζ : ℂ} (hζ : 0 < ζ.im) : HasDerivAt rootQ (2 * rootQ ζ)⁻¹ ζ := by
  have hf : HasDerivAt (fun p : ℂ => p ^ 2) (2 * rootQ ζ) (rootQ ζ) := by
    simpa using hasDerivAt_pow 2 (rootQ ζ)
  refine HasDerivAt.of_local_left_inverse continuous_rootQ.continuousAt hf ?_ ?_
  · exact mul_ne_zero two_ne_zero fun h => (rootQ_re_pos hζ.ne').ne' (by rw [h, Complex.zero_re])
  · filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hζ] with w hw
    exact rootQ_sq (show 0 < w.im from hw).le

/-! ### The slit map -/

/-- The slit map `w ↦ √(w - y)·√(w + y)`. -/
def slitF (y : ℝ) (w : ℂ) : ℂ := rootQ (w - y) * rootQ (w + y)

theorem slitF_sq (y : ℝ) {w : ℂ} (hw : 0 ≤ w.im) : slitF y w ^ 2 = w ^ 2 - (y : ℂ) ^ 2 := by
  have h1 : 0 ≤ (w - (y : ℂ)).im := by simpa using hw
  have h2 : 0 ≤ (w + (y : ℂ)).im := by simpa using hw
  rw [slitF, mul_pow, rootQ_sq h1, rootQ_sq h2]
  ring

theorem slitF_im_nonneg (y : ℝ) (w : ℂ) : 0 ≤ (slitF y w).im := by
  rw [slitF, Complex.mul_im]
  exact add_nonneg (mul_nonneg (rootQ_re_nonneg _) (rootQ_im_nonneg _))
    (mul_nonneg (rootQ_im_nonneg _) (rootQ_re_nonneg _))

theorem slitF_im_pos (y : ℝ) {w : ℂ} (hw : 0 < w.im) : 0 < (slitF y w).im := by
  have h1 : (w - (y : ℂ)).im ≠ 0 := by simpa using hw.ne'
  have h2 : (w + (y : ℂ)).im ≠ 0 := by simpa using hw.ne'
  rw [slitF, Complex.mul_im]
  exact add_pos (mul_pos (rootQ_re_pos h1) (rootQ_im_pos h2))
    (mul_pos (rootQ_im_pos h1) (rootQ_re_pos h2))

theorem continuous_slitF (y : ℝ) : Continuous (slitF y) :=
  (continuous_rootQ.comp (continuous_id.sub continuous_const)).mul
    (continuous_rootQ.comp (continuous_id.add continuous_const))

theorem norm_slitF_ge (y : ℝ) (w : ℂ) : ‖w‖ - |y| ≤ ‖slitF y w‖ := by
  rcases le_or_gt ‖w‖ |y| with h | h
  · exact le_trans (by linarith) (norm_nonneg _)
  · have hy : ‖(y : ℂ)‖ = |y| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have ha : ‖w‖ - |y| ≤ ‖w - y‖ := by
      have := norm_sub_norm_le w (y : ℂ)
      linarith
    have hb : ‖w‖ - |y| ≤ ‖w + y‖ := by
      have := norm_sub_le (w + y) (y : ℂ)
      rw [add_sub_cancel_right] at this
      linarith
    rw [slitF, norm_mul, norm_rootQ, norm_rootQ, ← Real.sqrt_mul (norm_nonneg _),
      show ‖w‖ - |y| = Real.sqrt ((‖w‖ - |y|) * (‖w‖ - |y|)) from
        (Real.sqrt_mul_self (by linarith)).symm]
    exact Real.sqrt_le_sqrt (mul_le_mul ha hb (by linarith) (norm_nonneg _))

theorem tendsto_slitF (y : ℝ) : Tendsto (slitF y) (cocompact ℂ) (cocompact ℂ) := by
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
  refine tendsto_atTop_mono (fun w => ?_)
    (tendsto_atTop_add_const_right _ (-|y|) tendsto_norm_cocompact_atTop)
  show ‖w‖ + -|y| ≤ dist (slitF y w) 0
  rw [dist_zero_right]
  linarith [norm_slitF_ge y w]

theorem continuous_chart (y : ℝ) : Continuous (atInfinity (slitF y)) := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, OnePoint.continuous_coe.comp (continuous_slitF y)⟩
  have h := OnePoint.tendsto_coe_infty (X := ℂ)
  rw [Filter.coclosedCompact_eq_cocompact] at h ⊢
  exact h.comp (tendsto_slitF y)

theorem differentiableAt_slitF (y : ℝ) {w : ℂ} (hw : 0 < w.im) :
    DifferentiableAt ℂ (slitF y) w := by
  have h1 : 0 < (w - (y : ℂ)).im := by simpa using hw
  have h2 : 0 < (w + (y : ℂ)).im := by simpa using hw
  have d1 : DifferentiableAt ℂ (fun z : ℂ => rootQ (z - y)) w :=
    (hasDerivAt_rootQ h1).differentiableAt.comp w (differentiableAt_id.sub_const _)
  have d2 : DifferentiableAt ℂ (fun z : ℂ => rootQ (z + y)) w :=
    (hasDerivAt_rootQ h2).differentiableAt.comp w (differentiableAt_id.add_const _)
  exact d1.mul d2

theorem slitF_real {y v : ℝ} (hy : 0 ≤ y) (hv : y ≤ v) :
    slitF y v = (Real.sqrt (v ^ 2 - y ^ 2) : ℂ) := by
  rw [slitF, ← Complex.ofReal_sub, ← Complex.ofReal_add, rootQ_ofReal (by linarith),
    rootQ_ofReal (by linarith), ← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith),
    show (v - y) * (v + y) = v ^ 2 - y ^ 2 by ring]

theorem slitF_axis (y : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    slitF y ((s : ℂ) * Complex.I) = (Real.sqrt (s ^ 2 + y ^ 2) : ℂ) * Complex.I := by
  have hr0 := Real.sqrt_nonneg (s ^ 2 + y ^ 2)
  have hr2 : ((Real.sqrt (s ^ 2 + y ^ 2) : ℝ) : ℂ) ^ 2 = (s : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ s ^ 2 + y ^ 2 by positivity)
  have hsq : slitF y ((s : ℂ) * Complex.I) ^ 2 =
      ((Real.sqrt (s ^ 2 + y ^ 2) : ℂ) * Complex.I) ^ 2 := by
    rw [slitF_sq y (by rw [axis_im]; exact hs)]
    linear_combination hr2 + ((s : ℂ) ^ 2 - (Real.sqrt (s ^ 2 + y ^ 2) : ℂ) ^ 2) * Complex.I_sq
  rcases hr0.lt_or_eq with hpos | hzero
  · exact eq_of_sq_eq_of_im (slitF_im_nonneg y _) (by rw [axis_im]; exact hpos) hsq
  · rw [← hzero] at hsq ⊢
    simpa using hsq

/-! ### The slit domain -/

/-- The closed segment `[0, i h]`. -/
def slit (h : ℝ) : Set ℂ := {z | z.re = 0 ∧ 0 ≤ z.im ∧ z.im ≤ h}

theorem H_diff_slit (h : ℝ) : H \ slit h = H \ seg h := by
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    exact ⟨hz, fun hs => hn ⟨hs.1, hs.2.1.le, hs.2.2⟩⟩
  · rintro ⟨hz, hn⟩
    exact ⟨hz, fun hs => hn ⟨hs.1, hz, hs.2.2⟩⟩

theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem isClosed_slit (h : ℝ) : IsClosed (slit h) := by
  have e : slit h = {z : ℂ | z.re = 0} ∩ ({z : ℂ | 0 ≤ z.im} ∩ {z : ℂ | z.im ≤ h}) := rfl
  rw [e]
  exact (isClosed_eq Complex.continuous_re continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))

theorem pt_inj : Function.Injective pt := OnePoint.coe_injective

theorem continuous_pt : Continuous pt := OnePoint.continuous_coe

theorem isPreconnected_dom {h : ℝ} (hh : 0 ≤ h) : IsPreconnected (H \ slit h) := by
  rw [H_diff_slit]
  exact isPreconnected_H_diff_seg hh

theorem mem_dom_top {h : ℝ} (hh : 0 ≤ h) : ((h + 1 : ℝ) : ℂ) * Complex.I ∈ H \ slit h := by
  refine ⟨show 0 < (((h + 1 : ℝ) : ℂ) * Complex.I).im by rw [axis_im]; linarith, fun hs => ?_⟩
  have := hs.2.2
  rw [axis_im] at this
  linarith

theorem isRegion_dom {h : ℝ} (hh : 0 ≤ h) : IsRegion (pt '' (H \ slit h)) :=
  ⟨OnePoint.isOpenMap_coe _ (isOpen_H.sdiff (isClosed_slit h)),
    ⟨_, _, mem_dom_top hh, rfl⟩, (isPreconnected_dom hh).image _ continuous_pt.continuousOn⟩

theorem isRegion_half : IsRegion half := by
  have he : H \ seg 0 = H := Set.ext fun z =>
    ⟨fun h => h.1, fun h => ⟨h, fun hs => absurd hs.2.2 (not_le.2 hs.2.1)⟩⟩
  have hp : IsPreconnected H := by
    rw [← he]
    exact isPreconnected_H_diff_seg le_rfl
  have hI : Complex.I ∈ H := show 0 < Complex.I.im by simp
  exact ⟨OnePoint.isOpenMap_coe _ isOpen_H, ⟨_, _, hI, rfl⟩, hp.image _ continuous_pt.continuousOn⟩

/-! ### The chart on the sphere -/

theorem chart_pt (y : ℝ) (z : ℂ) : atInfinity (slitF y) (pt z) = pt (slitF y z) := rfl

theorem chart_pole (y : ℝ) : atInfinity (slitF y) pole = pole := rfl

theorem localCoord_chart (y : ℝ) : localCoord (atInfinity (slitF y)) = slitF y := rfl

theorem not_mem_slit_of_sq {y : ℝ} {w p : ℂ} (hw : 0 < w.im)
    (hsq : p ^ 2 = w ^ 2 - (y : ℂ) ^ 2) (hp : 0 < p.im) : p ∉ slit y := by
  rintro ⟨hre, -, hle⟩
  have hpI : p = (p.im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
  rw [hpI] at hsq
  have hw2 : w ^ 2 = ((y ^ 2 - p.im ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-1 : ℂ) * hsq + (p.im : ℂ) ^ 2 * Complex.I_sq
  have h1 : (w ^ 2).im = 0 := by rw [hw2, Complex.ofReal_im]
  have h2 : 0 ≤ (w ^ 2).re := by rw [hw2, Complex.ofReal_re]; nlinarith
  have := im_eq_zero_of_sq h1 h2
  linarith

theorem slitF_mem {y : ℝ} {w : ℂ} (hw : w ∈ H) : slitF y w ∈ H \ slit y := by
  have hw' : 0 < w.im := hw
  exact ⟨slitF_im_pos y hw', not_mem_slit_of_sq hw' (slitF_sq y hw'.le) (slitF_im_pos y hw')⟩

theorem exists_slitF {y : ℝ} (hy : 0 ≤ y) {ζ : ℂ} (hζ : ζ ∈ H \ slit y) :
    ∃ w ∈ H, slitF y w = ζ := by
  obtain ⟨hζH, hζs⟩ := hζ
  have hζ' : 0 < ζ.im := hζH
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ζ ^ 2 + (y : ℂ) ^ 2) (by norm_num : 0 < 2)
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℂ, 0 ≤ w.im ∧ w ^ 2 = ζ ^ 2 + (y : ℂ) ^ 2 := by
    rcases le_total 0 z.im with h | h
    · exact ⟨z, h, hz⟩
    · exact ⟨-z, by rw [Complex.neg_im]; linarith, by rw [neg_sq]; exact hz⟩
  have hwpos : 0 < w.im := by
    rcases hw0.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hζs
      have e1 := congrArg Complex.re hw
      have e2 := congrArg Complex.im hw
      simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, ← h] at e1 e2
      have hre : ζ.re = 0 := by
        have h3 : ζ.re * ζ.im = 0 := by linear_combination (-1 / 2 : ℝ) * e2
        exact (mul_eq_zero.1 h3).resolve_right hζ'.ne'
      refine ⟨hre, hζ'.le, ?_⟩
      rw [hre] at e1
      nlinarith [mul_self_nonneg w.re]
  refine ⟨w, hwpos, eq_of_sq_eq_of_im (slitF_im_nonneg y w) hζ' ?_⟩
  rw [slitF_sq y hwpos.le, hw]
  ring

theorem slitF_injOn (y : ℝ) {w w' : ℂ} (hw : 0 < w.im) (hw' : 0 < w'.im)
    (h : slitF y w = slitF y w') : w = w' := by
  refine eq_of_sq_eq_of_im hw.le hw' ?_
  have h1 := slitF_sq y hw.le
  have h2 := slitF_sq y hw'.le
  rw [h] at h1
  linear_combination h2 - h1

theorem bijOn_chart {y : ℝ} (hy : 0 ≤ y) :
    BijOn (atInfinity (slitF y)) half (pt '' (H \ slit y)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, slitF_mem hw, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
    have h' : pt (slitF y w) = pt (slitF y w') := h
    exact congrArg pt (slitF_injOn y hw hw' (pt_inj h'))
  · rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨w, hw, rfl⟩ := exists_slitF hy hζ
    exact ⟨pt w, ⟨w, hw, rfl⟩, rfl⟩

theorem chart_zero {y : ℝ} (hy : 0 ≤ y) :
    atInfinity (slitF y) (pt 0) = pt ((y : ℂ) * Complex.I) := by
  have h := slitF_axis y (le_refl (0 : ℝ))
  rw [Complex.ofReal_zero, zero_mul, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hy] at h
  rw [chart_pt, h]

/-- **The slit chart.** -/
theorem chordChart_slit {y : ℝ} (hy : 0 ≤ y) :
    ChordChart (atInfinity (slitF y)) (pt '' (H \ slit y)) (pt ((y : ℂ) * Complex.I)) pole := by
  refine ⟨⟨⟨isRegion_half, isRegion_dom hy, bijOn_chart hy, (continuous_chart y).continuousOn,
    ?_⟩, (continuous_chart y).continuousOn⟩, chart_zero hy, rfl⟩
  rintro z ⟨w, hw, hwz⟩ -
  rw [← pt_inj hwz, localCoord_chart]
  exact differentiableAt_slitF y hw

/-! ### The mark -/

theorem chart_realPt {y u : ℝ} (hy : 0 ≤ y) (hu : y ≤ u) :
    atInfinity (slitF y) (realPt u) = realPt (Real.sqrt (u ^ 2 - y ^ 2)) := by
  show pt (slitF y (u : ℂ)) = pt ((Real.sqrt (u ^ 2 - y ^ 2) : ℝ) : ℂ)
  rw [slitF_real hy hu]

theorem chart_mark {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) :
    ∃ v, 0 ≤ v ∧ atInfinity (slitF y) (realPt v) = realPt x ∧
      BijOn (atInfinity (slitF y) ∘ realPt) (Ioi v) (realPt '' Ioi x) := by
  have key : ∀ a : ℝ, 0 ≤ a → y ≤ Real.sqrt (a ^ 2 + y ^ 2) ∧
      Real.sqrt (Real.sqrt (a ^ 2 + y ^ 2) ^ 2 - y ^ 2) = a := fun a ha => by
    refine ⟨?_, ?_⟩
    · calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy).symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg a))
    · rw [Real.sq_sqrt (by positivity), add_sub_cancel_right, Real.sqrt_sq ha]
  obtain ⟨kx1, kx2⟩ := key x hx
  have hv0 := Real.sqrt_nonneg (x ^ 2 + y ^ 2)
  refine ⟨Real.sqrt (x ^ 2 + y ^ 2), hv0, ?_, ?_, ?_, ?_⟩
  · rw [chart_realPt hy kx1, kx2]
  · intro u hu
    have hu' : Real.sqrt (x ^ 2 + y ^ 2) < u := hu
    have hyu : y ≤ u := kx1.trans hu'.le
    refine ⟨Real.sqrt (u ^ 2 - y ^ 2), ?_, (chart_realPt hy hyu).symm⟩
    show x < Real.sqrt (u ^ 2 - y ^ 2)
    rw [← kx2]
    exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  · intro u hu u' hu' h
    have hu1 : Real.sqrt (x ^ 2 + y ^ 2) < u := hu
    have hu1' : Real.sqrt (x ^ 2 + y ^ 2) < u' := hu'
    have hyu : y ≤ u := kx1.trans hu1.le
    have hyu' : y ≤ u' := kx1.trans hu1'.le
    have h' : realPt (Real.sqrt (u ^ 2 - y ^ 2)) = realPt (Real.sqrt (u' ^ 2 - y ^ 2)) := by
      rw [← chart_realPt hy hyu, ← chart_realPt hy hyu']
      exact h
    have h2 := Complex.ofReal_injective (pt_inj h')
    rw [Real.sqrt_inj (by nlinarith) (by nlinarith)] at h2
    exact (sq_eq_sq₀ (hv0.trans hu1.le) (hv0.trans hu1'.le)).1 (by linarith)
  · rintro _ ⟨a, ha, rfl⟩
    have ha' : x < a := ha
    have ha0 : 0 ≤ a := hx.trans ha'.le
    refine ⟨Real.sqrt (a ^ 2 + y ^ 2), ?_, ?_⟩
    · show Real.sqrt (x ^ 2 + y ^ 2) < Real.sqrt (a ^ 2 + y ^ 2)
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    · show atInfinity (slitF y) (realPt _) = realPt a
      rw [chart_realPt hy (key a ha0).1, (key a ha0).2]

end IGBlueprint.Lib.N1_2
