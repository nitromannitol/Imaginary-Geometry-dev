import IGBlueprint.Lib.PrintedP5S6aArc
import IGBlueprint.DiskWindow
import IGBlueprint.Lib.N27_4_FlatReflect
import IGBlueprint.Lib.N29_5FinLog
import IGBlueprint.Lib.N30_1DiskFiber

/-!
# IG IV, Theorem 1.7: the two sides of a simple arc

A conformal map of a half disk into the exterior of a hull which sends the real segment into the
hull has boundary values on the unit circle, read by the exterior chart, and their angle increases.
On the circle the chart of a simple arc runs once forward and once backward along the arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin

theorem isOpen_halfDisk' (R : ℝ) : IsOpen (halfDisk R) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball

theorem convex_halfDisk' (R : ℝ) : Convex ℝ (halfDisk R) :=
  (convex_halfSpace_im_gt (0 : ℝ)).inter (convex_ball _ _)

theorem mem_halfDisk' {R : ℝ} {z : ℂ} : z ∈ halfDisk R ↔ 0 < z.im ∧ ‖z‖ < R := by
  show 0 < z.im ∧ z ∈ ball (0 : ℂ) R ↔ _
  rw [mem_ball_zero_iff]

theorem nhdsWithin_halfDisk' {R y : ℝ} (hy : y ∈ Ioo (-R) R) :
    𝓝[halfDisk R] (y : ℂ) = 𝓝[H] (y : ℂ) := by
  have : (y : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.2 hy
  exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds this))

theorem neBot_halfDisk' {R y : ℝ} (hy : y ∈ Ioo (-R) R) : (𝓝[halfDisk R] (y : ℂ)).NeBot := by
  rw [nhdsWithin_halfDisk' hy, ← mem_closure_iff_nhdsWithin_neBot]
  have : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  rw [this]
  exact (Complex.ofReal_im y).ge

/-- A map of a half disk into the punctured disk whose modulus tends to one on the real segment
has boundary values `cis θ` there, with `θ` continuous and increasing; its argument extends
holomorphically across the segment. -/
theorem side_lift {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ g (halfDisk R))
    (hi : InjOn g (halfDisk R)) (hg : ∀ z ∈ halfDisk R, g z ≠ 0 ∧ ‖g z‖ < 1)
    (hl : ∀ y ∈ Ioo (-R) R, Tendsto (fun z => ‖g z‖) (𝓝[halfDisk R] (y : ℂ)) (𝓝 1)) :
    ∃ θ : ℝ → ℝ, ∃ A : ℂ → ℂ, ContinuousOn θ (Ioo (-R) R) ∧ StrictMonoOn θ (Ioo (-R) R) ∧
      (∀ y ∈ Ioo (-R) R, Tendsto g (𝓝[halfDisk R] (y : ℂ)) (𝓝 (cis (θ y)))) ∧
      DifferentiableOn ℂ A (ball 0 R) ∧ (∀ z ∈ halfDisk R, g z = Complex.exp (Complex.I * A z)) ∧
      A 0 = (θ 0 : ℂ) ∧ ∃ d : ℝ, 0 < d ∧ deriv A 0 = (d : ℂ) := by
  have hne : (halfDisk R).Nonempty := by
    refine ⟨(R / 2 : ℝ) * Complex.I, mem_halfDisk'.2 ⟨?_, ?_⟩⟩
    · simpa using hR
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
  obtain ⟨l, hlc, hle⟩ := N29_5Fin.exists_log_convex (convex_halfDisk' R) (isOpen_halfDisk' R) hne
    hd.continuousOn (fun z hz => (hg z hz).1)
  have hld : DifferentiableOn ℂ l (halfDisk R) := by
    intro z hz
    have hmem := (isOpen_halfDisk' R).mem_nhds hz
    have hcz : ContinuousAt l z := hlc.continuousAt hmem
    have hev : l =ᶠ[𝓝 z] fun w => l z + Complex.log (g w / g z) := by
      have h1 : ∀ᶠ w in 𝓝 z, ‖l w - l z‖ < 1 := by
        have := (hcz.sub_const (l z)).norm
        exact this.eventually_lt_const (by simp)
      filter_upwards [h1, hmem] with w hw hwm
      have hexp : Complex.exp (l w - l z) = g w / g z := by
        rw [Complex.exp_sub, hle w hwm, hle z hz]
      have him : |(l w - l z).im| < π :=
        (Complex.abs_im_le_norm _).trans_lt (hw.trans (by linarith [Real.pi_gt_three]))
      rw [← hexp, Complex.log_exp (abs_lt.1 him).1 (abs_lt.1 him).2.le]
      ring
    have hgz : DifferentiableAt ℂ g z := (hd z hz).differentiableAt hmem
    have hq : DifferentiableAt ℂ (fun w => g w / g z) z := hgz.div_const _
    have hsl : g z / g z ∈ Complex.slitPlane := by
      rw [div_self (hg z hz).1]
      exact Complex.one_mem_slitPlane
    exact (((hq.clog hsl).const_add (l z)).congr_of_eventuallyEq hev).differentiableWithinAt
  set c : ℂ := ((R / 4 : ℝ) : ℂ) with hc
  have hR4 : (0 : ℝ) < R / 4 := by positivity
  have hcm : MapsTo (fun w : ℂ => c * w) (halfDisk 4) (halfDisk R) := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_halfDisk'.1 hw
    refine mem_halfDisk'.2 ⟨?_, ?_⟩
    · rw [hc, Complex.im_ofReal_mul]
      exact mul_pos hR4 h1
    · rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR4.le]
      calc R / 4 * ‖w‖ < R / 4 * 4 := mul_lt_mul_of_pos_left h2 hR4
        _ = R := by ring
  set G0 : ℂ → ℂ := fun w => -Complex.I * l (c * w) with hG0
  have hexp : ∀ w ∈ halfDisk 4, Complex.exp (Complex.I * G0 w) = g (c * w) := by
    intro w hw
    have : Complex.I * G0 w = l (c * w) := by
      rw [hG0]
      show Complex.I * (-Complex.I * l (c * w)) = _
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [this, hle _ (hcm hw)]
  have him : ∀ w ∈ halfDisk 4, (G0 w).im = -Real.log ‖g (c * w)‖ := by
    intro w hw
    have h1 : ‖g (c * w)‖ = Real.exp (l (c * w)).re := by
      rw [← hle _ (hcm hw), Complex.norm_exp]
    rw [h1, Real.log_exp, hG0]
    show (-Complex.I * l (c * w)).im = _
    simp
  have hG0d : DifferentiableOn ℂ G0 (halfDisk 4) :=
    (hld.comp (differentiableOn_id.const_mul c) hcm).const_mul _
  have hG0i : InjOn G0 (halfDisk 4) := by
    intro a ha b hb hab
    have h1 : g (c * a) = g (c * b) := by rw [← hexp a ha, ← hexp b hb, hab]
    have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.2 hR4.ne'
    exact mul_left_cancel₀ hc0 (hi (hcm ha) (hcm hb) h1)
  have hG0H : MapsTo G0 (halfDisk 4) H := by
    intro w hw
    show 0 < (G0 w).im
    rw [him w hw, neg_pos]
    exact Real.log_neg (norm_pos_iff.2 (hg _ (hcm hw)).1) (hg _ (hcm hw)).2
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) 4 → c * (x : ℂ) = ((R / 4 * x : ℝ) : ℂ) ∧
      R / 4 * x ∈ Ioo (-R) R := by
    intro x hx
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hx
    refine ⟨by rw [hc]; push_cast; ring, ?_, ?_⟩
    · nlinarith [hx.1]
    · nlinarith [hx.2]
  have hG0l : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) 4 →
      Tendsto (fun w => (G0 w).im) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    intro x hx
    obtain ⟨hcx, hy⟩ := hreal x hx
    have hx4 : x ∈ Ioo (-4 : ℝ) 4 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hx
      exact hx
    rw [← nhdsWithin_halfDisk' hx4]
    have h1 : Tendsto (fun w => c * w) (𝓝[halfDisk 4] (x : ℂ)) (𝓝[halfDisk R] ((R / 4 * x : ℝ) : ℂ)) := by
      refine hcx ▸ ContinuousWithinAt.tendsto_nhdsWithin ?_ hcm
      exact (continuous_const.mul continuous_id).continuousWithinAt
    have h2 := (((hl _ hy).comp h1).log one_ne_zero).neg
    rw [Real.log_one, neg_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (him w hw).symm
  obtain ⟨G, hGd, hGe, hGr, hGp, hGm, -⟩ := N27_4.flat_reflect hG0d hG0i hG0H hG0l
  have h4 : ∀ y ∈ Ioo (-R) R, 4 / R * y ∈ Ioo (-4 : ℝ) 4 := by
    intro y hy
    have h1 : -(4 : ℝ) = 4 / R * -R := by field_simp
    have h2 : (4 : ℝ) = 4 / R * R := by field_simp
    have hp : (0 : ℝ) < 4 / R := by positivity
    have h3 := mul_lt_mul_of_pos_left hy.1 hp
    have h5 := mul_lt_mul_of_pos_left hy.2 hp
    rw [← h1] at h3
    rw [← h2] at h5
    exact ⟨h3, h5⟩
  have hmem : ∀ x ∈ Ioo (-4 : ℝ) 4, (x : ℂ) ∈ ball (0 : ℂ) 4 := by
    intro x hx
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hx
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.2 hR4.ne'
  have hcn : ‖c‖ = R / 4 := by rw [hc, Complex.norm_real, Real.norm_of_nonneg hR4.le]
  have hball : MapsTo (fun z => c⁻¹ * z) (ball (0 : ℂ) R) (ball (0 : ℂ) 4) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_inv, hcn, inv_mul_lt_iff₀ hR4]
    linarith
  have hhalf : ∀ z ∈ halfDisk R, c⁻¹ * z ∈ halfDisk 4 := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_halfDisk'.1 hz
    have hci : c⁻¹ = (((R / 4)⁻¹ : ℝ) : ℂ) := by rw [hc, Complex.ofReal_inv]
    refine mem_halfDisk'.2 ⟨?_, ?_⟩
    · rw [hci, Complex.im_ofReal_mul]
      exact mul_pos (inv_pos.2 hR4) h1
    · rw [hci, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hR4).le,
        inv_mul_lt_iff₀ hR4]
      linarith
  have h00 : (0 : ℝ) ∈ Ioo (-4 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
  have hGm0 : DifferentiableAt ℂ G 0 :=
    (hGd 0 (mem_ball_self (by norm_num))).differentiableAt (ball_mem_nhds 0 (by norm_num))
  refine ⟨fun y => (G ((4 / R * y : ℝ) : ℂ)).re, fun z => G (c⁻¹ * z), ?_, ?_, ?_,
    hGd.comp (differentiableOn_id.const_mul c⁻¹) hball, ?_, ?_, ?_⟩
  · refine Complex.continuous_re.comp_continuousOn (hGd.continuousOn.comp
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn ?_)
    exact fun y hy => hmem _ (h4 y hy)
  · intro a ha b hb hab
    exact hGm (h4 a ha) (h4 b hb) (mul_lt_mul_of_pos_left hab (by positivity))
  · intro y hy
    set x := 4 / R * y with hx
    have hx4 := h4 y hy
    have hcx : c * (x : ℂ) = y := by
      rw [(hreal x (hmem x hx4)).1]
      congr 1
      rw [hx]
      field_simp
    have hGx : G x = ((G x).re : ℂ) := by
      apply Complex.ext
      · simp
      · rw [Complex.ofReal_im]
        exact hGr x hx4
    have hcont : Tendsto (fun z => Complex.exp (Complex.I * G (c⁻¹ * z))) (𝓝[halfDisk R] (y : ℂ))
        (𝓝 (Complex.exp (Complex.I * G x))) := by
      have h1 : c⁻¹ * (y : ℂ) = x := by rw [← hcx, inv_mul_cancel_left₀ hc0]
      have h2 : ContinuousAt G (c⁻¹ * (y : ℂ)) :=
        h1.symm ▸ hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hmem x hx4))
      have h3 : ContinuousAt (fun z => Complex.exp (Complex.I * G (c⁻¹ * z))) (y : ℂ) :=
        (continuousAt_const.mul (h2.comp (f := fun z => c⁻¹ * z)
          (continuousAt_const.mul continuousAt_id))).cexp
      have h4 := h3.tendsto
      rw [h1] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have hcis : Complex.exp (Complex.I * G x) = cis (G x).re := by
      unfold cis
      rw [mul_comm]
      congr 2
    rw [hcis] at hcont
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hGe (hhalf z hz), hexp _ (hhalf z hz), mul_inv_cancel_left₀ hc0]
  · intro z hz
    show g z = Complex.exp (Complex.I * G (c⁻¹ * z))
    rw [hGe (hhalf z hz), hexp _ (hhalf z hz), mul_inv_cancel_left₀ hc0]
  · show G (c⁻¹ * 0) = ((G ((4 / R * 0 : ℝ) : ℂ)).re : ℂ)
    rw [mul_zero, mul_zero, Complex.ofReal_zero]
    have := hGr 0 h00
    rw [Complex.ofReal_zero] at this
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      exact this
  · obtain ⟨d, hd0, hde⟩ := hGp 0 h00
    rw [Complex.ofReal_zero] at hde
    refine ⟨(R / 4)⁻¹ * d, mul_pos (inv_pos.2 hR4) hd0, ?_⟩
    have h1 : HasDerivAt (fun z => c⁻¹ * z) c⁻¹ 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul c⁻¹
    have h2 : HasDerivAt G (deriv G 0) (c⁻¹ * 0) := by
      rw [mul_zero]; exact hGm0.hasDerivAt
    have h3 : HasDerivAt (fun z => G (c⁻¹ * z)) (deriv G 0 * c⁻¹) 0 := h2.comp 0 h1
    rw [h3.deriv, hde, hc]
    push_cast
    ring

/-! ## Side charts in the exterior of a hull -/

/-- A conformal map of a half disk into the exterior of a hull, with the real segment sent into
the hull, has boundary values on the circle of the exterior chart. -/
theorem hull_side {K : Set ℂ} (h : Hull K) {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hfc : ContinuousOn f (closure (halfDisk R))) (hfi : InjOn f (halfDisk R))
    (hfd : DifferentiableOn ℂ f (halfDisk R)) (hm : ∀ z ∈ halfDisk R, f z - c ∈ ext K)
    (hb : ∀ y ∈ Ioo (-R) R, f y - c ∈ K) :
    ∃ θ : ℝ → ℝ, ∃ A : ℂ → ℂ, ContinuousOn θ (Ioo (-R) R) ∧ StrictMonoOn θ (Ioo (-R) R) ∧
      (∀ y ∈ Ioo (-R) R,
        Tendsto (fun z => J K (f z - c)) (𝓝[halfDisk R] (y : ℂ)) (𝓝 (cis (θ y))) ∧
        F K (cis (θ y)) = f y - c) ∧
      DifferentiableOn ℂ A (ball 0 R) ∧
      (∀ z ∈ halfDisk R, J K (f z - c) = Complex.exp (Complex.I * A z)) ∧
      A 0 = (θ 0 : ℂ) ∧ ∃ d : ℝ, 0 < d ∧ deriv A 0 = (d : ℂ) := by
  have hlim : ∀ y ∈ Ioo (-R) R, Tendsto (fun z => f z - c) (𝓝[halfDisk R] (y : ℂ)) (𝓝 (f y - c)) := by
    intro y hy
    have : (y : ℂ) ∈ closure (halfDisk R) := mem_closure_iff_nhdsWithin_neBot.2 (neBot_halfDisk' hy)
    exact ((hfc _ this).mono subset_closure).sub_const c
  have hnorm : ∀ y ∈ Ioo (-R) R,
      Tendsto (fun z => ‖J K (f z - c)‖) (𝓝[halfDisk R] (y : ℂ)) (𝓝 1) := by
    intro y hy
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨ε, hε, hn⟩ := h.J_near ha
      filter_upwards [(hlim y hy).eventually (ball_mem_nhds _ hε), self_mem_nhdsWithin] with z hz hzm
      exact hn _ (hm z hzm) ⟨_, hb y hy, hz⟩
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (mem_punc.1 (h.J_mem (hm z hz))).1.trans ha
  have hgd : DifferentiableOn ℂ (fun z => J K (f z - c)) (halfDisk R) :=
    h.J_diff.comp (hfd.sub_const c) hm
  have hgi : InjOn (fun z => J K (f z - c)) (halfDisk R) := by
    intro a ha b hb' hab
    have h1 := congrArg (F K) hab
    rw [h.F_J (hm a ha), h.F_J (hm b hb')] at h1
    exact hfi ha hb' (sub_left_injective h1)
  obtain ⟨θ, A, hθc, hθm, hθ, hAd, hAe, hA0, hAp⟩ := side_lift hR hgd hgi
    (fun z hz => ⟨(mem_punc.1 (h.J_mem (hm z hz))).2, (mem_punc.1 (h.J_mem (hm z hz))).1⟩) hnorm
  refine ⟨θ, A, hθc, hθm, fun y hy => ⟨hθ y hy, ?_⟩, hAd, hAe, hA0, hAp⟩
  have := neBot_halfDisk' hy
  have hn : ‖cis (θ y)‖ = 1 := by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I _
  have h0 : cis (θ y) ≠ 0 := Complex.exp_ne_zero _
  have hF : Tendsto (fun z => F K (J K (f z - c))) (𝓝[halfDisk R] (y : ℂ)) (𝓝 (F K (cis (θ y)))) := by
    refine (h.F_cont (cis (θ y)) ⟨mem_closedBall_zero_iff.2 hn.le, h0⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hθ y hy, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with z hz
    have := mem_punc.1 (h.J_mem (hm z hz))
    exact ⟨mem_closedBall_zero_iff.2 this.1.le, this.2⟩
  refine tendsto_nhds_unique hF ((hlim y hy).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (h.F_J (hm z hz)).symm

/-- Every point of a hull in the closure of its exterior is the value of the chart on the circle. -/
theorem hull_circle {K : Set ℂ} (h : Hull K) {y : ℂ} (hy : y ∈ K) (hc : y ∈ closure (ext K)) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ F K a = y := by
  obtain ⟨z, hz, hzl⟩ := mem_closure_iff_seq_limit.1 hc
  have hw : ∀ n, J K (z n) ∈ closedBall (0 : ℂ) 1 :=
    fun n => mem_closedBall_zero_iff.2 (mem_punc.1 (h.J_mem (hz n))).1.le
  obtain ⟨a, ha, φ, hφ, hal⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hw
  have hzl' := hzl.comp hφ.tendsto_atTop
  have ha0 : a ≠ 0 := by
    intro h0
    set e := Real.exp (capOf K) with he
    have hepos : 0 < e := Real.exp_pos _
    have hb : 0 < ‖y‖ + 1 + 5 * e := by positivity
    have h1 : ∀ᶠ n in atTop, ‖J K (z (φ n))‖ < e / (‖y‖ + 1 + 5 * e) := by
      have := hal.norm
      rw [h0, norm_zero] at this
      exact this.eventually_lt_const (div_pos hepos hb)
    have h2 : ∀ᶠ n in atTop, ‖z (φ n)‖ < ‖y‖ + 1 := hzl'.norm.eventually_lt_const (by linarith)
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    have hm := mem_punc.1 (h.J_mem (hz (φ n)))
    have hest := h.F_est hm.1.le hm.2
    rw [h.F_J (hz (φ n)), ← he] at hest
    have h3 : ‖(e : ℂ) / J K (z (φ n))‖ ≤ ‖z (φ n)‖ + 5 * e := by
      have := norm_sub_le (z (φ n)) (z (φ n) - (e : ℂ) / J K (z (φ n)))
      rw [sub_sub_cancel] at this
      linarith
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hepos.le,
      div_le_iff₀ (norm_pos_iff.2 hm.2)] at h3
    rw [lt_div_iff₀ hb] at hn1
    nlinarith [norm_nonneg (J K (z (φ n)))]
  have hF : Tendsto (fun n => F K (J K (z (φ n)))) atTop (𝓝 (F K a)) := by
    refine (h.F_cont a ⟨ha, ha0⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hal, ?_⟩)
    exact Eventually.of_forall fun n => ⟨hw _, (mem_punc.1 (h.J_mem (hz (φ n)))).2⟩
  have he : F K a = y :=
    tendsto_nhds_unique hF (hzl'.congr fun n => (h.F_J (hz (φ n))).symm)
  refine ⟨a, le_antisymm (mem_closedBall_zero_iff.1 ha) (not_lt.1 fun hlt => ?_), he⟩
  exact Hull.ext_disjoint (h.F_mem (mem_punc.2 ⟨hlt, ha0⟩)) (he.symm ▸ hy)

end IGBlueprint.PrintedP5
