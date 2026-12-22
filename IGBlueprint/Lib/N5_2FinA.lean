import IGBlueprint.Lib.N21_3ExtLog
import SupercriticalConformalCovariance.GM24.Bridge
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Node 5.2, final assembly, part A: univalent maps of the disc fixing the real diameter

`Sym R Q`: `Q` is holomorphic and injective on the disc of radius `R`, real on the real diameter,
maps the upper half into the upper half plane, and fixes `0`.

* `Sym.deriv_real`: the derivative is a positive real number on the diameter;
* `Sym.exists_lift`: a continuous argument of the derivative which vanishes on the diameter.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint

/-- Univalent on the disc of radius `R`, real on the diameter, preserving the upper side,
fixing `0`. -/
structure Sym (R : ℝ) (Q : ℂ → ℂ) : Prop where
  pos : 0 < R
  diff : DifferentiableOn ℂ Q (ball 0 R)
  inj : InjOn Q (ball 0 R)
  real : ∀ x : ℝ, |x| < R → (Q x).im = 0
  up : ∀ z ∈ ball (0 : ℂ) R, 0 < z.im → 0 < (Q z).im
  zero : Q 0 = 0

namespace Sym

variable {R : ℝ} {Q : ℂ → ℂ}

theorem mem_ball_real {x : ℝ} : (x : ℂ) ∈ ball (0 : ℂ) R ↔ |x| < R := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]

theorem real_eq (h : Sym R Q) {x : ℝ} (hx : |x| < R) : Q x = ((Q x).re : ℂ) :=
  Complex.ext (by simp) (by simp [h.real x hx])

theorem mono (h : Sym R Q) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) : Sym r Q :=
  ⟨hr, h.diff.mono (ball_subset_ball hrR), h.inj.mono (ball_subset_ball hrR),
    fun x hx => h.real x (hx.trans_le hrR), fun z hz => h.up z (ball_subset_ball hrR hz), h.zero⟩

theorem hasDerivAt (h : Sym R Q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    HasDerivAt Q (deriv Q z) z :=
  (h.diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt

theorem deriv_ne (h : Sym R Q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) : deriv Q z ≠ 0 :=
  QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj hz

theorem deriv_im (h : Sym R Q) {x : ℝ} (hx : |x| < R) : (deriv Q x).im = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Q (t : ℂ)) (deriv Q x) x :=
    (h.hasDerivAt (mem_ball_real.2 hx)).comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => (Q (t : ℂ)).im) (deriv Q x).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h1
  have h3 : (fun t : ℝ => (Q (t : ℂ)).im) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with t ht
    exact h.real t ht
  exact h2.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h3)

theorem deriv_re_pos (h : Sym R Q) {x : ℝ} (hx : |x| < R) : 0 < (deriv Q x).re := by
  have hxb := mem_ball_real.2 hx
  have h0 : (0 : ℝ) ≤ (deriv Q x).re := by
    have hv : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I (0 : ℝ) := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add
        (x : ℂ)
      simpa using this
    have h1 : HasDerivAt (fun t : ℝ => Q ((x : ℂ) + (t : ℂ) * Complex.I))
        (deriv Q x * Complex.I) (0 : ℝ) := by
      have hq := h.hasDerivAt hxb
      rw [show (x : ℂ) = (x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I by simp] at hq
      have h6 := hq.comp (0 : ℝ) hv
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h6
      exact h6
    have h2 : HasDerivAt (fun t : ℝ => (Q ((x : ℂ) + (t : ℂ) * Complex.I)).im)
        (deriv Q x * Complex.I).im (0 : ℝ) :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have he : (deriv Q x * Complex.I).im = (deriv Q x).re := by simp
    rw [he] at h2
    have h3 := h2.hasDerivWithinAt (s := Ioi 0)
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at h3
    refine ge_of_tendsto h3 ?_
    have hc : Tendsto (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have := hv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    filter_upwards [hc (isOpen_ball.mem_nhds hxb), self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    have h4 := h.up _ ht (by simpa using ht0')
    rw [slope_def_field]
    have h5 : (Q ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).im = 0 := by
      simpa using h.real x hx
    rw [h5, sub_zero, sub_zero]
    exact (div_pos h4 ht0').le
  refine lt_of_le_of_ne h0 fun he => h.deriv_ne hxb ?_
  exact Complex.ext he.symm (h.deriv_im hx)

theorem strictMono (h : Sym R Q) :
    StrictMonoOn (fun x : ℝ => (Q (x : ℂ)).re) {x : ℝ | |x| < R} := by
  have hd : ∀ x : ℝ, |x| < R → HasDerivAt (fun t : ℝ => (Q (t : ℂ)).re) (deriv Q x).re x :=
    fun x hx => Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (h.hasDerivAt (mem_ball_real.2 hx)).comp_ofReal
  have hS : {x : ℝ | |x| < R} = Ioo (-R) R := by
    ext x
    simp [abs_lt]
  rw [hS]
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => ?_) fun x hx => ?_
  · exact (hd x (abs_lt.2 hx)).continuousAt.continuousWithinAt
  · rw [interior_Ioo] at hx
    rw [(hd x (abs_lt.2 hx)).deriv]
    exact h.deriv_re_pos (abs_lt.2 hx)

/-- **Reflection**: `Q (conj z) = conj (Q z)`. -/
theorem conj_eq (h : Sym R Q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    Q (star z) = star (Q z) := by
  have hcm : ∀ w ∈ ball (0 : ℂ) R, star w ∈ ball (0 : ℂ) R := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rwa [norm_star]
  have hd : DifferentiableOn ℂ (fun w => star (Q (star w))) (ball 0 R) := by
    intro w hw
    have h1 := (h.hasDerivAt (hcm w hw)).differentiableAt
    have h2 : DifferentiableAt ℂ (star ∘ Q ∘ star) w := by
      have h3 := h1.star_star
      rwa [star_star] at h3
    exact h2.differentiableWithinAt
  have hpre : IsPreconnected (ball (0 : ℂ) R) := (convex_ball _ _).isPreconnected
  have hfr : ∃ᶠ w in 𝓝[≠] (0 : ℂ), star (Q (star w)) = Q w := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := {0}ᶜ))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Complex.ofReal_ne_zero.2 hx
    refine ht.frequently ?_
    refine Eventually.frequently ?_
    have : ∀ᶠ x : ℝ in 𝓝 0, |x| < R :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using h.pos)
    filter_upwards [nhdsWithin_le_nhds this] with x hx
    have hs : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
    rw [hs, h.real_eq hx]
    exact Complex.conj_ofReal _
  have he := (hd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (h.diff.analyticOnNhd isOpen_ball) hpre (mem_ball_self h.pos) hfr
  have h3 := he hz
  have h4 := congrArg star h3
  simp only [star_star] at h4
  exact h4

theorem down (h : Sym R Q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) (hi : z.im < 0) :
    (Q z).im < 0 := by
  have hz' : star z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff] at hz ⊢
    rwa [norm_star]
  have h1 := h.up _ hz' (by
    show 0 < (star z).im
    rw [Complex.star_def, Complex.conj_im]
    linarith)
  rw [h.conj_eq hz, Complex.star_def, Complex.conj_im] at h1
  linarith

/-- A continuous argument of the derivative on the whole disc, which vanishes on the diameter. -/
theorem exists_lift (h : Sym R Q) : ∃ a : ℂ → ℝ, Lift (ball 0 R) Q a ∧
    ∀ x : ℝ, |x| < R → a x = 0 := by
  have hR := h.pos
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hq0 : deriv Q 0 ≠ 0 := h.deriv_ne h00
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hsc : ∀ w ∈ ball (0 : ℂ) 1, (R : ℂ) * w ∈ ball (0 : ℂ) R := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    nlinarith [norm_nonneg w]
  have hdd : DifferentiableOn ℂ (deriv Q) (ball 0 R) := h.diff.deriv isOpen_ball
  obtain ⟨L, hLd, hL0, hLe⟩ := N21_3.exists_log_ball
    (h := fun w => deriv Q ((R : ℂ) * w) / deriv Q 0)
    ((hdd.comp ((differentiable_id.const_mul (R : ℂ)).differentiableOn) hsc).div_const _)
    (fun w hw => div_ne_zero (h.deriv_ne (hsc w hw)) hq0) (by simp [div_self hq0])
  have hdiv : ∀ z ∈ ball (0 : ℂ) R, z / (R : ℂ) ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]
    exact hz
  have hLc : ContinuousOn (fun z : ℂ => L (z / (R : ℂ))) (ball 0 R) :=
    hLd.continuousOn.comp (continuous_id.div_const _).continuousOn hdiv
  have hqr : deriv Q 0 = ((deriv Q 0).re : ℂ) := by
    refine Complex.ext (by simp) ?_
    have := h.deriv_im (x := 0) (by simpa using hR)
    simpa using this
  have hqp : 0 < (deriv Q 0).re := by
    have := h.deriv_re_pos (x := 0) (by simpa using hR)
    simpa using this
  have hex : ∀ z ∈ ball (0 : ℂ) R, deriv Q z =
      (Real.exp ((L (z / (R : ℂ))).re) * (deriv Q 0).re : ℝ) * cis (L (z / (R : ℂ))).im := by
    intro z hz
    have e1 := hLe _ (hdiv z hz)
    simp only [mul_div_cancel₀ _ hRC] at e1
    have e2 : deriv Q z = Complex.exp (L (z / (R : ℂ))) * deriv Q 0 := by
      rw [e1, div_mul_cancel₀ _ hq0]
    rw [e2]
    conv_lhs => rw [← Complex.re_add_im (L (z / (R : ℂ))), Complex.exp_add, hqr]
    unfold cis
    push_cast
    ring
  have hlift : Lift (ball 0 R) Q (fun z => (L (z / (R : ℂ))).im) := by
    refine ⟨Complex.continuous_im.comp_continuousOn hLc, fun z hz => ⟨h.deriv_ne hz, ?_⟩⟩
    have hp : 0 < Real.exp ((L (z / (R : ℂ))).re) * (deriv Q 0).re :=
      mul_pos (Real.exp_pos _) hqp
    have hn : ‖deriv Q z‖ = Real.exp ((L (z / (R : ℂ))).re) * (deriv Q 0).re := by
      rw [hex z hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
      unfold cis
      rw [Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hn]
    exact hex z hz
  refine ⟨_, hlift, fun x hx => ?_⟩
  -- the argument is a continuous function on the diameter with cosine one
  set g : ℝ → ℝ := fun x => (L ((x : ℂ) / (R : ℂ))).im with hg
  have hgc : ContinuousOn g (Ioo (-R) R) := by
    have h1 := hlift.1
    exact h1.comp Complex.continuous_ofReal.continuousOn
      fun y hy => mem_ball_real.2 (abs_lt.2 hy)
  have hcos : ∀ y ∈ Ioo (-R) R, Real.cos (g y) = 1 := by
    intro y hy
    have hyb := mem_ball_real.2 (abs_lt.2 hy)
    have e := hex y hyb
    have him := congrArg Complex.im e
    have hre := congrArg Complex.re e
    rw [h.deriv_im (abs_lt.2 hy), Complex.im_ofReal_mul] at him
    rw [Complex.re_ofReal_mul] at hre
    have hp : 0 < Real.exp ((L ((y : ℂ) / (R : ℂ))).re) * (deriv Q 0).re :=
      mul_pos (Real.exp_pos _) hqp
    have hs : Real.sin (g y) = 0 := by
      have : (cis (g y)).im = Real.sin (g y) := by
        unfold cis
        rw [Complex.exp_ofReal_mul_I_im]
      rw [← this]
      exact (mul_eq_zero.1 him.symm).resolve_left hp.ne'
    have hc : 0 < Real.cos (g y) := by
      have h1 : (cis (g y)).re = Real.cos (g y) := by
        unfold cis
        rw [Complex.exp_ofReal_mul_I_re]
      rw [← h1]
      have h2 := h.deriv_re_pos (abs_lt.2 hy)
      rw [hre] at h2
      exact (mul_pos_iff_of_pos_left hp).1 h2
    have := Real.sin_sq_add_cos_sq (g y)
    rw [hs] at this
    nlinarith
  have h0m : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have hg0 : g 0 = 0 := by
    simp [hg, hL0]
  show g x = 0
  by_contra hne
  have hxm : x ∈ Ioo (-R) R := abs_lt.1 hx
  have hpre := (isPreconnected_Ioo (a := -R) (b := R)).image g hgc
  -- a value between `0` and `g x` with cosine different from one
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 (hcos x hxm)
  have hπ := Real.pi_gt_three
  have hbig : 1 ≤ |g x| := by
    have hn0 : n ≠ 0 := by
      rintro rfl
      apply hne
      rw [← hn]
      simp
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    rw [← hn, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)]
    nlinarith
  have hmem : ∃ y ∈ Ioo (-R) R, |g y| = 1 := by
    have h2 := (isPreconnected_Ioo (a := -R) (b := R)).image (fun y => |g y|)
      (continuous_abs.comp_continuousOn hgc)
    have h3 := h2.ordConnected.out (mem_image_of_mem _ h0m) (mem_image_of_mem _ hxm)
      (show (1 : ℝ) ∈ Icc |g 0| |g x| from ⟨by rw [hg0]; simp, hbig⟩)
    exact h3
  obtain ⟨y, hy, hy1⟩ := hmem
  have h5 := hcos y hy
  rw [← Real.cos_abs, hy1] at h5
  exact absurd h5 (ne_of_lt (by simpa using Real.cos_one_le.trans_lt (by norm_num)))

end Sym

end IGBlueprint.Lib.N5_2Fin
