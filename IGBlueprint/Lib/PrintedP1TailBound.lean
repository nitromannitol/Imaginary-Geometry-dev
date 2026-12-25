import IGBlueprint.Lib.PrintedP1TailChart
import IGBlueprint.Lib.N79_2LocalZero
import IGBlueprint.Lib.N80_1GreenDisk
import IGBlueprint.Lib.N29_1JacobianBranch
import IGBlueprint.Lib.N20_1
import IGBlueprint.Lib.PrintedP1Persist
import IGBlueprint.Lib.N27_5BankCross
import IGBlueprint.Lib.N21_2SequenceExterior

/-! The difference of the means of two times of a path, near a point of the older trace which the
later path does not come near: it is bounded uniformly in the later time. The disc coordinate of the
later time reflects across the circle to a univalent map, and a distortion estimate bounds the
argument of its derivative. -/

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal
namespace IGBlueprint.PrintedIV.Tail
open scoped Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N29_1

/-- The radius on which the distortion estimate is used. -/
noncomputable def reflRadius (d : ℝ) : ℝ :=
  d / (4 * (2 * QuantumZipper.CA.Koebe.koebeGrowthConst + 2)) / 2

theorem reflRadius_pos {d : ℝ} (hd : 0 < d) : 0 < reflRadius d := by
  have := QuantumZipper.CA.Koebe.koebeGrowthConst_pos
  unfold reflRadius; positivity

theorem reflRadius_le {d : ℝ} (hd : 0 < d) : reflRadius d ≤ d / 16 := by
  have h := QuantumZipper.CA.Koebe.koebeGrowthConst_pos
  have h1 : d / (4 * (2 * QuantumZipper.CA.Koebe.koebeGrowthConst + 2)) ≤ d / 8 :=
    div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith)
  unfold reflRadius; linarith

/-- The estimate for a univalent map of a disc which is real on the real axis, maps the upper half
upwards and moves points no higher than they are. -/
theorem reflected_bounds {F : ℂ → ℂ} {d : ℝ} (hd : 0 < d) (hF : DifferentiableOn ℂ F (ball 0 d))
    (hinj : InjOn F (ball 0 d)) (hreal : ∀ z ∈ ball (0 : ℂ) d, z.im = 0 → (F z).im = 0)
    (hup : ∀ z ∈ ball (0 : ℂ) d, 0 < z.im → 0 < (F z).im ∧ (F z).im ≤ z.im) :
    (∀ z ∈ ball (0 : ℂ) (reflRadius d), 0 < (deriv F z).re) ∧
      ∀ z ∈ ball (0 : ℂ) (reflRadius d), ‖F z - F 0‖ ≤ 4 * d := by
  set K := 2 * QuantumZipper.CA.Koebe.koebeGrowthConst + 2 with hKdef
  have hK2 : 2 ≤ K := by
    have := QuantumZipper.CA.Koebe.koebeGrowthConst_pos
    rw [hKdef]; linarith
  have hK0 : 0 < K := by linarith
  set g : ℂ → ℂ := fun z => F z - F 0 with hg
  have hgd : DifferentiableOn ℂ g (ball 0 d) := hF.sub_const _
  have hginj : InjOn g (ball 0 d) := fun a ha b hb h => hinj ha hb (sub_left_injective h)
  have hg0 : g 0 = 0 := by simp [hg]
  have h0d : (0 : ℂ) ∈ ball (0 : ℂ) d := mem_ball_self hd
  have hF0 : (F 0).im = 0 := hreal 0 h0d (by simp)
  set c : ℝ := (deriv F 0).re with hc
  have hderiv : deriv F 0 = (c : ℂ) := by
    have hdF : HasDerivAt F (deriv F 0) ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      exact (hF.differentiableAt (isOpen_ball.mem_nhds h0d)).hasDerivAt
    have h1 : HasDerivAt (fun x : ℝ => (F (x : ℂ)).im) (deriv F 0).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdF.comp_ofReal
    have h2 : (fun x : ℝ => (F (x : ℂ)).im) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hd) hd] with x hx
      refine hreal _ ?_ (by simp)
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact hx
    have h3 : HasDerivAt (fun x : ℝ => (F (x : ℂ)).im) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h2
    have h4 := h1.unique h3
    exact Complex.ext (by simp [hc]) (by simpa using h4)
  have hgderiv : deriv g 0 = (c : ℂ) := by rw [hg, deriv_sub_const, hderiv]
  have hnear : ∀ z : ℂ, ‖z‖ ≤ d / 2 → ‖g z - c * z‖ ≤ K * |c| * ‖z‖ ^ 2 / d := by
    intro z hz
    have h := IGBlueprint.Lib.N8_2Arc.koebe_near hd hgd hginj hg0 hz
    rwa [hgderiv, Complex.norm_real, Real.norm_eq_abs] at h
  -- the derivative at the centre is positive and at most two
  have hc2 : 0 < c ∧ c ≤ 2 := by
    set h : ℝ := d / (2 * K) with hh
    have hh0 : 0 < h := by positivity
    have hhd : h ≤ d / 4 := by
      rw [hh]; exact div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith)
    set z : ℂ := (h : ℂ) * Complex.I with hz
    have hzn : ‖z‖ = h := by
      rw [hz, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hh0.le]
    have hzim : z.im = h := by simp [hz]
    have hzB : z ∈ ball (0 : ℂ) d := by
      rw [mem_ball_zero_iff, hzn]; linarith
    have h1 := hnear z (by rw [hzn]; linarith)
    have h2 : K * |c| * ‖z‖ ^ 2 / d = |c| * h / 2 := by
      rw [hzn, hh]; field_simp
    rw [h2] at h1
    have h3 := (abs_im_le_norm (g z - c * z)).trans h1
    have h4 : (g z - c * z).im = (F z).im - c * h := by
      simp [hg, hz, hF0, Complex.mul_im]
    rw [h4, abs_le] at h3
    obtain ⟨h5, h6⟩ := hup z hzB (by rw [hzim]; exact hh0)
    rw [hzim] at h6
    have hcpos : 0 < c := by
      by_contra hneg
      rw [not_lt] at hneg
      rw [abs_of_nonpos hneg] at h3
      nlinarith [h3.2]
    refine ⟨hcpos, ?_⟩
    rw [abs_of_pos hcpos] at h3
    have : c * h ≤ 2 * h := by nlinarith [h3.1]
    exact le_of_mul_le_mul_right this hh0
  obtain ⟨hc0, hc2⟩ := hc2
  set ρ : ℝ := d / (4 * K) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρd : ρ ≤ d / 8 := by
    rw [hρ]; exact div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith)
  have hsub : ∀ z ∈ ball (0 : ℂ) (ρ / 2), ‖z‖ < ρ / 2 := fun z hz => mem_ball_zero_iff.1 hz
  have hrr : reflRadius d = ρ / 2 := rfl
  rw [hrr]
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hzn := hsub z hz
    have hzB : z ∈ ball (0 : ℂ) d := by
      rw [mem_ball_zero_iff]; linarith
    set E : ℂ → ℂ := fun w => g w - c * w with hE
    have hcl : closure (ball z (ρ / 2)) ⊆ ball (0 : ℂ) d := by
      refine closure_ball_subset_closedBall.trans fun w hw => ?_
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_le_insert' w z
      linarith
    have hEd : DiffContOnCl ℂ E (ball z (ρ / 2)) :=
      ((hgd.sub (differentiableOn_id.const_mul _)).mono hcl).diffContOnCl
    have hEb : ∀ w ∈ sphere z (ρ / 2), ‖E w‖ ≤ K * c * ρ ^ 2 / d := by
      intro w hw
      rw [mem_sphere, dist_eq_norm] at hw
      have hw1 : ‖w‖ ≤ ρ := by
        have := norm_le_insert' w z
        linarith
      have h1 := hnear w (by linarith)
      rw [abs_of_pos hc0] at h1
      refine h1.trans ?_
      gcongr
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hEd hEb
    have h2 : K * c * ρ ^ 2 / d / (ρ / 2) = c / 2 := by
      rw [hρ]; field_simp; ring
    rw [h2] at h1
    have h3 : deriv E z = deriv F z - c := by
      have hgz : HasDerivAt g (deriv F z) z :=
        ((hF.differentiableAt (isOpen_ball.mem_nhds hzB)).hasDerivAt).sub_const _
      have := hgz.sub ((hasDerivAt_id z).const_mul (c : ℂ))
      rw [mul_one] at this
      exact this.deriv
    rw [h3] at h1
    have h4 := (abs_re_le_norm (deriv F z - c)).trans h1
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h4
    linarith [h4.1]
  · have hzn := hsub z hz
    have h1 := hnear z (by linarith)
    rw [abs_of_pos hc0] at h1
    have h2 : K * c * ‖z‖ ^ 2 / d ≤ K * c * ρ ^ 2 / d := by
      gcongr
      linarith
    have h3 : K * c * ρ ^ 2 / d = c * ρ / 4 := by
      rw [hρ]; field_simp
    have h4 : ‖g z‖ ≤ ‖g z - c * z‖ + ‖(c : ℂ) * z‖ := by
      simpa using norm_add_le (g z - c * z) ((c : ℂ) * z)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le] at h4
    have h5 : c * ‖z‖ ≤ 2 * (ρ / 2) := mul_le_mul hc2 hzn.le (norm_nonneg _) (by norm_num)
    have h6 : c * ρ ≤ 2 * ρ := mul_le_mul_of_nonneg_right hc2 hρ0.le
    change ‖g z‖ ≤ 4 * d
    linarith [h1.trans (h2.trans h3.le)]

/-- The harmonic measure of the arc of the upper half disc of radius `R`. -/
noncomputable def arcMeasure (R : ℝ) (v : ℂ) : ℝ := 2 - 2 / π * arg ((v - R) / (v + R))

theorem arcRatio_im {R : ℝ} {v : ℂ} (hv : v + R ≠ 0) :
    ((v - R) / (v + R)).im = 2 * R * v.im / normSq (v + R) := by
  have h0 : normSq (v + R) ≠ 0 := by simpa using hv
  rw [div_im]
  simp only [sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im]
  field_simp
  ring

theorem add_ofReal_ne_zero {R : ℝ} {v : ℂ} (hv : 0 < v.im) : v + R ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem arcRatio_im_pos {R : ℝ} (hR : 0 < R) {v : ℂ} (hv : 0 < v.im) :
    0 < ((v - R) / (v + R)).im := by
  rw [arcRatio_im (add_ofReal_ne_zero hv)]
  exact div_pos (by positivity) (normSq_pos.2 (add_ofReal_ne_zero hv))

theorem arcMeasure_nonneg {R : ℝ} (v : ℂ) : 0 ≤ arcMeasure R v := by
  have h1 : 2 / π * arg ((v - R) / (v + R)) ≤ 2 / π * π :=
    mul_le_mul_of_nonneg_left (arg_le_pi _) (by positivity)
  rw [div_mul_cancel₀ _ Real.pi_ne_zero] at h1
  unfold arcMeasure
  linarith

theorem harmonicAt_arcMeasure {R : ℝ} (hR : 0 < R) {v : ℂ} (hv : 0 < v.im) :
    InnerProductSpace.HarmonicAt (arcMeasure R) v := by
  have hm : (v - R) / (v + R) ∈ slitPlane :=
    mem_slitPlane_iff.2 (Or.inr (arcRatio_im_pos hR hv).ne')
  have ha : AnalyticAt ℂ (fun w : ℂ => log ((w - R) / (w + R))) v :=
    AnalyticAt.clog (((analyticAt_id.sub analyticAt_const).div
      (analyticAt_id.add analyticAt_const) (add_ofReal_ne_zero hv))) hm
  have h1 := (InnerProductSpace.harmonicAt_const (x := v) (2 : ℝ)).sub
    (ha.harmonicAt_im.const_smul (c := 2 / π))
  refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun w => ?_)).1 h1
  simp [arcMeasure, log_im]

/-- At the arc the harmonic measure tends to one. -/
theorem tendsto_arcMeasure_arc {R : ℝ} (hR : 0 < R) {ζ : ℂ} (hζ : ‖ζ‖ = R) (hi : 0 < ζ.im) :
    Tendsto (arcMeasure R) (𝓝 ζ) (𝓝 1) := by
  have h0 : ζ + R ≠ 0 := add_ofReal_ne_zero hi
  have hre : ((ζ - R) / (ζ + R)).re = 0 := by
    have hn : ζ.re * ζ.re + ζ.im * ζ.im = R * R := by
      have := Complex.normSq_eq_norm_sq ζ
      rw [hζ, normSq_apply] at this
      rw [this, sq]
    rw [div_re, ← add_div, div_eq_zero_iff]
    left
    simp only [sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im]
    linear_combination hn
  have him := arcRatio_im_pos hR hi
  have harg : arg ((ζ - R) / (ζ + R)) = π / 2 :=
    arg_eq_pi_div_two_iff.2 ⟨hre, him⟩
  have hm : (ζ - R) / (ζ + R) ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr him.ne')
  have hc : ContinuousAt (fun w : ℂ => arg ((w - R) / (w + R))) ζ :=
    (continuousAt_arg hm).comp (f := fun w : ℂ => (w - R) / (w + R))
      ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) h0)
  have h1 := (tendsto_const_nhds (x := (2 : ℝ))).sub
    ((tendsto_const_nhds (x := 2 / π)).mul hc.tendsto)
  have h2 : (2 : ℝ) - 2 / π * arg ((ζ - R) / (ζ + R)) = 1 := by
    rw [harg]; field_simp; ring
  rw [h2] at h1
  exact h1

/-- At the middle of the diameter the harmonic measure of the arc tends to zero. -/
theorem tendsto_arcMeasure_zero {R : ℝ} (hR : 0 < R) :
    Tendsto (arcMeasure R) (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 0) := by
  have h0 : (0 : ℂ) + R ≠ 0 := by simpa using hR.ne'
  have hval : ((0 : ℂ) - R) / (0 + R) = -1 := by
    rw [zero_sub, zero_add, neg_div, div_self (by exact_mod_cast hR.ne')]
  have hc : Tendsto (fun w : ℂ => (w - R) / (w + R)) (𝓝[QuantumZipper.H] (0 : ℂ))
      (𝓝[{z : ℂ | 0 ≤ z.im}] (-1)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hval]
      exact (((continuousAt_id.sub continuousAt_const).div
        (continuousAt_id.add continuousAt_const) h0).tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (arcRatio_im_pos hR hw).le
  have harg : Tendsto arg (𝓝[{z : ℂ | 0 ≤ z.im}] (-1)) (𝓝 π) :=
    tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (by simp) (by simp)
  have h1 := (tendsto_const_nhds (x := (2 : ℝ))).sub
    ((tendsto_const_nhds (x := 2 / π)).mul (harg.comp hc))
  have h2 : (2 : ℝ) - 2 / π * π = 0 := by
    rw [div_mul_cancel₀ _ Real.pi_ne_zero, sub_self]
  rw [h2] at h1
  exact h1

/-- A harmonic function on an upper half disc which is bounded by `M` and has the limit zero at
every point of the diameter outside a finite set is bounded by `M` times the harmonic measure
of the arc. -/
theorem harmonic_le_arcMeasure {R M : ℝ} (hR : 0 < R) (hM0 : 0 ≤ M) {h : ℂ → ℝ}
    (hh : InnerProductSpace.HarmonicOnNhd h (halfBall R)) (hM : ∀ v ∈ halfBall R, h v ≤ M)
    (E : Finset ℝ) (hE : ∀ x : ℝ, x ∈ Ioo (-R) R → x ∉ E →
      Tendsto h (𝓝[halfBall R] (x : ℂ)) (𝓝 0)) :
    ∀ v ∈ halfBall R, h v ≤ M * arcMeasure R v := by
  intro v hv
  set F : Finset ℝ := insert R (insert (-R) E) with hF
  set L : ℝ → ℂ → ℝ := fun x w => Real.log (2 * R) - Real.log ‖w - x‖ with hL
  have hsub : ∀ x ∈ F, x ∈ Icc (-R) R → ∀ w ∈ halfBall R, 0 ≤ L x w := by
    intro x _ hx w hw
    have h1 : 0 < ‖w - x‖ := by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
      have h2 : 0 < w.im := hw.2
      rw [h] at h2
      simp at h2
    have h2 : ‖w - x‖ ≤ 2 * R := by
      have h3 := norm_sub_le w (x : ℂ)
      rw [norm_real, Real.norm_eq_abs] at h3
      have h4 := mem_ball_zero_iff.1 hw.1
      have h5 : |x| ≤ R := abs_le.2 hx
      linarith
    exact sub_nonneg.2 (Real.log_le_log h1 h2)
  set G : Finset ℝ := F.filter fun x => x ∈ Icc (-R) R with hG
  have hGn : ∀ w ∈ halfBall R, 0 ≤ ∑ x ∈ G, L x w := fun w hw =>
    Finset.sum_nonneg fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact hsub x h1 h2 w hw
  have hLh : ∀ x : ℝ, ∀ w ∈ halfBall R, InnerProductSpace.HarmonicAt (L x) w := by
    intro x w hw
    have h1 : w - x ≠ 0 := by
      refine sub_ne_zero.2 fun h => ?_
      have h2 : 0 < w.im := hw.2
      rw [h] at h2
      simp at h2
    have ha : AnalyticAt ℂ (fun w : ℂ => w - x) w := analyticAt_id.sub analyticAt_const
    exact (InnerProductSpace.harmonicAt_const (x := w) (Real.log (2 * R))).sub
      (ha.harmonicAt_log_norm h1)
  have key : ∀ ε > 0, h v - M * arcMeasure R v - ε * ∑ x ∈ G, L x v ≤ 0 := by
    intro ε hε
    set f : ℂ → ℝ := fun w => h w - M * arcMeasure R w - ε * ∑ x ∈ G, L x w with hf
    have hfh : InnerProductSpace.HarmonicOnNhd f (halfBall R) := by
      intro w hw
      have hs : ∀ S : Finset ℝ, InnerProductSpace.HarmonicAt (fun w => ∑ x ∈ S, L x w) w := by
        intro S
        induction S using Finset.induction with
        | empty => simpa using InnerProductSpace.harmonicAt_const (x := w) (0 : ℝ)
        | insert a S ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hLh a w hw).add ih
      exact ((hh w hw).sub ((harmonicAt_arcMeasure hR hw.2).const_smul (c := M))).sub
        ((hs G).const_smul (c := ε))
    refine IGBlueprint.Lib.N79_2.harmonic_nonpos (isOpen_halfBall R)
      (convex_halfBall R).isPreconnected (isBounded_ball.subset inter_subset_left)
      (fun h => ?_) hfh (fun ζ hζ hζU η hη => ?_) v hv
    · have h1 : (0 : ℂ) ∈ halfBall R := h ▸ mem_univ _
      exact lt_irrefl (0 : ℝ) (by simpa [QuantumZipper.H] using h1.2)
    have hζn : ‖ζ‖ ≤ R := by
      have h1 := closure_mono (inter_subset_left : halfBall R ⊆ ball 0 R) hζ
      rw [closure_ball _ hR.ne', mem_closedBall_zero_iff] at h1
      exact h1
    have hζi : 0 ≤ ζ.im := by
      have h1 : halfBall R ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => (le_of_lt hz.2 : 0 ≤ z.im)
      exact closure_minimal h1 (isClosed_le continuous_const continuous_im) hζ
    by_cases hbad : ∃ x ∈ G, ζ = (x : ℂ)
    · obtain ⟨x, hx, rfl⟩ := hbad
      have h1 : Tendsto (fun w : ℂ => ‖w - x‖) (𝓝[halfBall R] (x : ℂ)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h2 : Continuous fun w : ℂ => ‖w - x‖ := by fun_prop
          have h3 := h2.tendsto (x : ℂ)
          rw [sub_self, norm_zero] at h3
          exact h3.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw
          refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
          have h2 : 0 < w.im := hw.2
          rw [h] at h2
          simp at h2
      have h2 := Real.tendsto_log_nhdsGT_zero.comp h1
      filter_upwards [h2.eventually_lt_atBot (Real.log (2 * R) - (|M| + 1) / ε),
        self_mem_nhdsWithin] with w hw hwU
      have h3 : (|M| + 1) / ε < L x w := by
        simp only [hL, Function.comp_apply] at hw ⊢; linarith
      have h4 : L x w ≤ ∑ y ∈ G, L y w :=
        Finset.single_le_sum (f := fun y => L y w) (fun y hy => by
          obtain ⟨a, b⟩ := Finset.mem_filter.1 hy
          exact hsub y a b w hwU) hx
      have h5 : |M| + 1 < ε * ∑ y ∈ G, L y w := by
        have := (div_lt_iff₀ hε).1 (h3.trans_le h4)
        linarith
      have h6 : h w - M * arcMeasure R w ≤ |M| := by
        have := mul_nonneg hM0 (arcMeasure_nonneg (R := R) w)
        linarith [hM w hwU, le_abs_self M]
      change f w < η
      simp only [hf]
      linarith [abs_nonneg M]
    have hlow : ∀ w ∈ halfBall R, f w ≤ h w - M * arcMeasure R w := fun w hw => by
      have := mul_nonneg hε.le (hGn w hw)
      simp only [hf]; linarith
    rcases hζi.lt_or_eq with hpos | hzero
    · -- a point of the arc
      have hR' : ‖ζ‖ = R := by
        refine le_antisymm hζn (not_lt.1 fun hlt => hζU ⟨mem_ball_zero_iff.2 hlt, hpos⟩)
      have h1 := ((tendsto_arcMeasure_arc hR hR' hpos).const_mul M).mono_left
        (nhdsWithin_le_nhds (s := halfBall R))
      rw [mul_one] at h1
      filter_upwards [h1.eventually_const_lt (show M - η < M by linarith),
        self_mem_nhdsWithin] with w hw hwU
      have := hlow w hwU
      have := hM w hwU
      linarith
    · have hζr : ζ = (ζ.re : ℂ) := Complex.ext (by simp) (by simp [← hzero])
      have hmemF : ∀ x ∈ F, x ∈ Icc (-R) R → x ∈ G := fun x a b => Finset.mem_filter.2 ⟨a, b⟩
      have habs : |ζ.re| ≤ R := (abs_re_le_norm ζ).trans hζn
      have hne : ∀ x ∈ G, ζ.re ≠ x := fun x hx h => hbad ⟨x, hx, by rw [hζr, h]⟩
      have h1 : ζ.re ≠ R := hne R (hmemF R (by simp [hF]) ⟨by linarith, le_rfl⟩)
      have h2 : ζ.re ≠ -R := hne (-R) (hmemF (-R) (by simp [hF]) ⟨le_rfl, by linarith⟩)
      have h3 : ζ.re ∈ Ioo (-R) R :=
        ⟨lt_of_le_of_ne (abs_le.1 habs).1 (Ne.symm h2), lt_of_le_of_ne (abs_le.1 habs).2 h1⟩
      have h4 : ζ.re ∉ E := fun h =>
        hne ζ.re (hmemF ζ.re (by simp [hF, h]) ⟨h3.1.le, h3.2.le⟩) rfl
      have h5 := hE ζ.re h3 h4
      rw [← hζr] at h5
      filter_upwards [h5.eventually_lt_const hη, self_mem_nhdsWithin] with w hw hwU
      have := hlow w hwU
      have := mul_nonneg hM0 (arcMeasure_nonneg (R := R) w)
      linarith
  by_contra hcon
  rw [not_le] at hcon
  set S := ∑ x ∈ G, L x v with hS
  have hS0 : 0 ≤ S := hGn v hv
  set δ := h v - M * arcMeasure R v with hδ
  have hδ0 : 0 < δ := by linarith
  have h1 := key (δ / (2 * (S + 1))) (by positivity)
  have h2 : δ / (2 * (S + 1)) * S ≤ δ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

theorem deriv_im_zero_of_real {F : ℂ → ℂ} {d x : ℝ} (hF : DifferentiableOn ℂ F (ball 0 d))
    (hreal : ∀ z ∈ ball (0 : ℂ) d, z.im = 0 → (F z).im = 0) (hx : (x : ℂ) ∈ ball (0 : ℂ) d) :
    (deriv F x).im = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (F (t : ℂ)).im) (deriv F x).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (x : ℝ)
      (hF.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt.comp_ofReal
  have h2 : (fun t : ℝ => (F (t : ℂ)).im) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    have h3 : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ ball (0 : ℂ) d :=
      Complex.continuous_ofReal.continuousAt.eventually_mem (isOpen_ball.mem_nhds hx)
    filter_upwards [h3] with t ht
    exact hreal _ ht (by simp)
  exact h1.unique ((hasDerivAt_const (x : ℝ) (0 : ℝ)).congr_of_eventuallyEq h2)

/-- Continuity of the Jacobian integral on the disc. -/
theorem continuousOn_jacobianIntegral {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    DifferentiableOn ℂ (jacobianIntegral W T) D := by
  have hcont : ContinuousOn (jacobianIntegral W T) D := by
    intro z hz
    obtain ⟨ht, hy⟩ := traj_spec hW hz
    have hn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : traj W T z u * cis (-W u.toNNReal) ≠ 1 := by
      intro he
      have h := congrArg norm he
      rw [norm_mul, norm_cis, mul_one, norm_one] at h
      exact (mem_ball_zero_iff.1 (hy u hu).1).ne h
    have he := IGBlueprint.Lib.N29_1.jacobianIntegral_tracking hW (fun u hu => (hy u hu).2) hn
      (fun u hu => (mem_ball_zero_iff.1 (hy u hu).1).le)
    rwa [ht] at he
  have hdd : DifferentiableOn ℂ (deriv (radialInv W T)) D :=
    ((radialInv_differentiableOn hW).analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn
  exact fun u hu => (differentiableAt_of_exp_eq Metric.isOpen_ball hdd hcont
    (fun z hz => IGBlueprint.Lib.N29_1.exp_jacobianIntegral hW hz) hu).differentiableWithinAt

theorem norm_radialInv_le_self {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖radialInv W T z‖ ≤ ‖z‖ := by
  refine (IGBlueprint.Lib.N20_1.norm_radialInv_le hW hz le_rfl).trans ?_
  have h1 : Real.exp (-((T : ℝ) * (1 - ‖z‖) / (1 + ‖z‖))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact div_nonneg (mul_nonneg T.2 (by linarith)) (by positivity)
  exact mul_le_of_le_one_right (norm_nonneg _) h1

/-- The disc coordinate of a later time `u`, written in the chart of time `s`, is the exponential
of a univalent map which is real on the real axis. -/
theorem later_coordinate {e : PlaneRay} {B : ℝ} (he : e.geometricTo B) {s u θ d : ℝ} (hsu : s < u)
    (huB : u ≤ B) (hd : 0 < d) (hdπ : d ≤ π)
    (hA : ∀ v ∈ halfBall d, tchart e s θ v ∈ e.exterior u) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball 0 d) ∧ InjOn Φ (ball 0 d) ∧
      (∀ z ∈ ball (0 : ℂ) d, z.im = 0 → (Φ z).im = 0) ∧
      (∀ v ∈ halfBall d, 0 < (Φ v).im ∧ (Φ v).im ≤ v.im) ∧
      (∀ v ∈ halfBall d, e.jCoord u (tchart e s θ v) = Complex.exp (Complex.I * Φ v)) ∧
      (∀ v ∈ halfBall d,
        radialInv (e.inward s).W (u - s).toNNReal (e.jCoord u (tchart e s θ v))
          = Complex.exp (Complex.I * ((θ : ℂ) + v))) ∧
      (∀ v ∈ halfBall d, Φ v = θ + v + Complex.I *
        logRatio D (radialInv (e.inward s).W (u - s).toNNReal) (-((u - s).toNNReal : ℝ))
          (e.jCoord u (tchart e s θ v))) := by
  have htip : ∀ t ≤ B, reciprocalDisk (e.trace t) t (e.inv t) := fun t ht =>
    ((he.2.2.2 t ht).2.1).1
  have hfs := htip s (hsu.le.trans huB)
  have hfu := htip u huB
  set T := (u - s).toNNReal with hT
  set W := (e.inward s).W with hWdef
  have hTr : (T : ℝ) = u - s := Real.coe_toNNReal _ (sub_nonneg.2 hsu.le)
  have hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)) :=
    IGBlueprint.Lib.N29_1.inward_continuous_to he s T (by rw [hTr]; linarith)
  set F : ℂ → ℂ := fun v => e.jCoord u (tchart e s θ v) with hF
  have hFmem : ∀ v ∈ halfBall d, F v ∈ (puncDisc : Set ℂ) := fun v hv => jCoord_mem hfu (hA v hv)
  have hFD : ∀ v ∈ halfBall d, F v ∈ D := fun v hv => (hFmem v hv).1
  have hF0 : ∀ v ∈ halfBall d, F v ≠ 0 := fun v hv => (hFmem v hv).2
  have hFd : ∀ v ∈ halfBall d, DifferentiableAt ℂ F v := fun v hv =>
    (hasDerivAt_jCoord hfu (hA v hv)).differentiableAt.comp v (differentiableAt_tchart hfs hv.2)
  have hG : ∀ v ∈ halfBall d, radialInv W T (F v) = Complex.exp (Complex.I * ((θ : ℂ) + v)) := by
    intro v hv
    have h := (IGBlueprint.Lib.N25_6.exterior_anchor_sew_to he hsu huB (hA v hv)).1
    rw [jCoord_tchart hfs hv.2] at h
    exact h.symm
  obtain ⟨hq, -, hqe⟩ := logRatio_radialInv hW
  set q : ℂ → ℂ := fun v => logRatio D (radialInv W T) (-(T : ℝ)) (F v) with hqdef
  set Φ0 : ℂ → ℂ := fun v => θ + v + Complex.I * q v with hΦ0
  have hexp : ∀ v ∈ halfBall d, F v = Complex.exp (Complex.I * Φ0 v) := by
    intro v hv
    have h1 := hqe (F v) (hFD v hv)
    rw [if_neg (hF0 v hv), hG v hv] at h1
    have h2 : Complex.I * Φ0 v = Complex.I * ((θ : ℂ) + v) - q v := by
      simp only [hΦ0]
      rw [mul_add, ← mul_assoc, Complex.I_mul_I]
      ring
    rw [h2, Complex.exp_sub]
    simp only [hqdef]
    rw [h1, div_div_cancel₀ (Complex.exp_ne_zero _)]
  have hΦ0d : DifferentiableOn ℂ Φ0 (halfBall d) := by
    intro v hv
    have h1 : DifferentiableAt ℂ q v :=
      ((hq.differentiableAt (isOpen_ball.mem_nhds (hFD v hv))).comp v (hFd v hv))
    exact ((differentiableAt_id.const_add _).add (h1.const_mul _)).differentiableWithinAt
  have him : ∀ v ∈ halfBall d, 0 < (Φ0 v).im ∧ (Φ0 v).im ≤ v.im := by
    intro v hv
    have h1 : ‖F v‖ < 1 := mem_ball_zero_iff.1 (hFD v hv)
    have h2 : ‖F v‖ = Real.exp (-(Φ0 v).im) := by
      rw [hexp v hv, Complex.norm_exp]; simp [Complex.mul_re]
    have h3 := norm_radialInv_le_self hW h1
    rw [hG v hv, norm_exp_chartArg, h2, Real.exp_le_exp] at h3
    rw [h2, Real.exp_lt_one_iff] at h1
    exact ⟨by linarith, by linarith⟩
  have hinj : InjOn Φ0 (halfBall d) := by
    intro v hv w hw h
    have h1 : F v = F w := by rw [hexp v hv, hexp w hw, h]
    have h2 := congrArg (radialInv W T) h1
    rw [hG v hv, hG w hw] at h2
    exact injOn_tchart (θ := θ) hfs hdπ hv hw (by simp only [tchart, h2])
  have hb : ∀ t ∈ Ioo ((0 : ℝ) - d) (0 + d),
      Tendsto (fun z => (Φ0 z).im) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
    intro t ht
    rw [zero_sub, zero_add] at ht
    have htB : (t : ℂ) ∈ ball (0 : ℂ) d := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]; exact ht
    have hmem : ∀ᶠ z in 𝓝[QuantumZipper.H] (t : ℂ), z ∈ halfBall d := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htB)] with z hz hz'
      exact ⟨hz', hz⟩
    have h1 : Tendsto (fun z : ℂ => z.im) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
      have := (Complex.continuous_im.tendsto (t : ℂ)).mono_left
        (nhdsWithin_le_nhds (s := QuantumZipper.H))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (hmem.mono fun z hz => (him z hz).1.le) (hmem.mono fun z hz => (him z hz).2)
  have h00 : ball ((0 : ℝ) : ℂ) d ∩ QuantumZipper.H = halfBall d := by rw [ofReal_zero]; rfl
  obtain ⟨Φ, h1, h2, h3, -, h5⟩ :=
    IGBlueprint.Lib.N27_4.exists_schwarz_inj_extension_of_im_zero (Φ := Φ0) (x₀ := 0) hd
      (by rw [h00]; exact hΦ0d) (by rw [h00]; exact fun z hz => (him z hz).1)
      (by rw [h00]; exact hinj) hb
  rw [h00] at h2
  rw [ofReal_zero] at h1 h3 h5
  refine ⟨Φ, h1, h5, h3, fun v hv => ?_, fun v hv => ?_, hG, fun v hv => h2 hv⟩
  · rw [h2 hv]; exact him v hv
  · rw [h2 hv]; exact hexp v hv

theorem mem_halfBall_nhds {d x : ℝ} (hx : x ∈ Ioo (-d) d) : (𝓝[halfBall d] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
  have hx' : |x| < d := abs_lt.2 hx
  set t := min ε (d - |x|) / 2 with ht
  have ht0 : 0 < t := by
    have : 0 < min ε (d - |x|) := lt_min hε (by linarith)
    rw [ht]; positivity
  have hn : ‖(t : ℂ) * Complex.I‖ = t := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_real, Real.norm_of_nonneg ht0.le]
  refine ⟨(x : ℂ) + (t : ℂ) * Complex.I, ⟨mem_ball_zero_iff.2 ?_, ?_⟩, ?_⟩
  · refine (norm_add_le _ _).trans_lt ?_
    rw [norm_real, Real.norm_eq_abs, hn]
    have := min_le_right ε (d - |x|)
    linarith
  · show 0 < ((x : ℂ) + (t : ℂ) * Complex.I).im
    simpa using ht0
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hn]
    have := min_le_left ε (d - |x|)
    linarith

/-- The boundary values of the chart vanish on no interval. -/
theorem boundary_ne_zero {e : PlaneRay} {s θ d x ε : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (hdπ : d ≤ π) {b : ℝ → ℂ} (hbv : ∀ y : ℝ, e.inv s (cpt (θ + y)) = pt (b y))
    (hbl : ∀ y : ℝ, Tendsto (tchart e s θ) (𝓝[{v : ℂ | 0 ≤ v.im}] (y : ℂ)) (𝓝 (b y)))
    (hx : x ∈ Ioo (-d) d) (hε : 0 < ε) : ∃ y ∈ Ioo (-d) d, |y - x| < ε ∧ b y ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hx' : |x| < d := abs_lt.2 hx
  set r := min ε (d - |x|) with hr
  have hr0 : 0 < r := lt_min hε (by linarith)
  have hsub : ball (x : ℂ) r ⊆ ball (0 : ℂ) d := by
    refine ball_subset_ball' ?_
    rw [dist_zero_right, norm_real, Real.norm_eq_abs]
    have := min_le_right ε (d - |x|)
    linarith
  have hHB : QuantumZipper.H ∩ ball (x : ℂ) r ⊆ halfBall d := fun z hz => ⟨hsub hz.2, hz.1⟩
  have hval : ∀ y : ℝ, tchart e s θ y = b y := by
    intro y
    have h1 : Complex.exp (Complex.I * ((θ : ℂ) + y)) = cis (θ + y) := by
      unfold cis; congr 1; push_cast; ring
    change value (e.inv s (pt (Complex.exp (Complex.I * ((θ : ℂ) + y))))) = b y
    rw [h1]
    change value (e.inv s (cpt (θ + y))) = b y
    rw [hbv]; rfl
  have hreal0 : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → tchart e s θ z = 0 := by
    intro z hz hzi
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hzi])
    have h1 : |z.re - x| < r := by
      have h2 := (abs_re_le_norm (z - x)).trans_lt (mem_ball_iff_norm.1 hz)
      simpa using h2
    have h2 : |z.re| < d := by
      have h3 := (abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 (hsub hz))
      exact h3
    rw [hzr, hval]
    exact hcon z.re (abs_lt.1 h2) (h1.trans_le (min_le_left _ _))
  have hc : ContinuousOn (tchart e s θ) (QuantumZipper.Hbar ∩ ball (x : ℂ) r) := by
    intro z hz
    have hzi : 0 ≤ z.im := hz.1
    rcases hzi.lt_or_eq with h | h
    · exact (differentiableAt_tchart hf h).continuousAt.continuousWithinAt
    · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h])
      have h1 := hbl z.re
      rw [← hzr, ← hval, ← hzr] at h1
      exact h1.mono_left (nhdsWithin_mono _ fun w hw => hw.1)
  obtain ⟨G, hG, hGe, -⟩ := QuantumZipper.CA.exists_reflection_extension (g := tchart e s θ)
    (x := x) (r := r) (fun z hz => (differentiableAt_tchart hf hz.1).differentiableWithinAt) hc
    (fun z hz hzi => by rw [hreal0 z hz hzi]; simp)
  have hxB : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr0
  have hfreq : ∃ᶠ z in 𝓝[≠] (x : ℂ), G z = 0 := by
    have h1 : Tendsto (fun t : ℝ => (x : ℂ) + t) (𝓝[>] 0) (𝓝[≠] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Continuous fun t : ℝ => (x : ℂ) + t := by fun_prop
        have h3 := h2.tendsto 0
        rw [ofReal_zero, add_zero] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simpa using ht.ne'
    refine h1.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT hr0] with t ht
    have h2 : (x : ℂ) + t ∈ ball (x : ℂ) r := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg ht.1.le]
      exact ht.2
    have h3 : ((x : ℂ) + t).im = 0 := by simp
    rw [hGe ⟨h3.ge, h2⟩]
    exact hreal0 _ h2 h3
  have hG0 := (hG.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball _ _).isPreconnected hxB hfreq
  have hpt : ∀ t : ℝ, 0 < t → t < r →
      (x : ℂ) + (t : ℂ) * Complex.I ∈ halfBall d ∧ tchart e s θ ((x : ℂ) + (t : ℂ) * Complex.I) = 0 := by
    intro t ht htr
    have h1 : (x : ℂ) + (t : ℂ) * Complex.I ∈ ball (x : ℂ) r := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, norm_real,
        Real.norm_of_nonneg ht.le]
      exact htr
    have h2 : 0 < ((x : ℂ) + (t : ℂ) * Complex.I).im := by simpa using ht
    refine ⟨hHB ⟨h2, h1⟩, ?_⟩
    rw [← hGe ⟨h2.le, h1⟩]
    exact hG0 h1
  obtain ⟨a1, a2⟩ := hpt (r / 3) (by positivity) (by linarith)
  obtain ⟨b1, b2⟩ := hpt (r / 2) (by positivity) (by linarith)
  have h := injOn_tchart hf hdπ a1 b1 (a2.trans b2.symm)
  have h' := congrArg Complex.im h
  simp at h'
  linarith

theorem lifted_harmonic (e : PlaneRay) (ρ u q C : ℝ) (z : ℂ) :
    (e.lifted ρ u).harmonic q C z
      = C - (-e.U u + ρ * -e.V u / 2) / Real.sqrt q
        - 2 / Real.sqrt q * arg (1 - z * cis (e.U u))
        - ρ / Real.sqrt q * arg (1 - z * cis (e.V u)) := by
  change (CircleWord.reciprocal (-e.U u) (-e.V u) ρ).harmonic q C z = _
  unfold CircleWord.harmonic CircleWord.reciprocal
  simp [CircleWord.v, CircleWord.ρ, Fin.sum_univ_one]

theorem abs_lifted_harmonic_le (e : PlaneRay) (ρ u q C : ℝ) (z : ℂ) {Um Vm : ℝ}
    (hU : |e.U u| ≤ Um) (hV : |e.V u| ≤ Vm) :
    |(e.lifted ρ u).harmonic q C z|
      ≤ |C| + (Um + |ρ| * Vm / 2) / Real.sqrt q + 2 / Real.sqrt q * π + |ρ| / Real.sqrt q * π := by
  rw [lifted_harmonic]
  have hs : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have h1 : |(-e.U u + ρ * -e.V u / 2) / Real.sqrt q| ≤ (Um + |ρ| * Vm / 2) / Real.sqrt q := by
    rw [abs_div, abs_of_nonneg hs]
    refine div_le_div_of_nonneg_right ?_ hs
    refine (abs_add_le _ _).trans (add_le_add (by rwa [abs_neg]) ?_)
    rw [abs_div, abs_mul, abs_neg, abs_two]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (abs_nonneg _)) (by norm_num)
  have h2 : ∀ (c : ℝ) (y : ℂ), |c * arg y| ≤ |c| * π := fun c y => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_arg_le_pi y) (abs_nonneg _)
  have h3 := h2 (2 / Real.sqrt q) (1 - z * cis (e.U u))
  have h4 := h2 (ρ / Real.sqrt q) (1 - z * cis (e.V u))
  rw [abs_of_nonneg (div_nonneg zero_le_two hs)] at h3
  rw [abs_div, abs_of_nonneg hs] at h4
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add le_rfl h1)) h3)) h4)

theorem continuousAt_argTerm {z0 c : ℂ} (hz : ‖z0‖ = 1) (hc : ‖c‖ = 1) (hne : z0 * c ≠ 1) :
    ContinuousAt (fun z : ℂ => arg (1 - z * c)) z0 := by
  have h1 : ‖z0 * c‖ = 1 := by rw [norm_mul, hz, hc, mul_one]
  have h2 : (z0 * c).re < 1 := by
    have h3 : (z0 * c).re ≤ 1 := h1 ▸ re_le_norm _
    refine lt_of_le_of_ne h3 fun h => hne ?_
    have h4 := Complex.normSq_eq_norm_sq (z0 * c)
    rw [h1, normSq_apply, h] at h4
    have h5 : (z0 * c).im = 0 := mul_self_eq_zero.1 (by nlinarith)
    exact Complex.ext (by simpa using h) (by simpa using h5)
  have hm : 1 - z0 * c ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by
    rw [sub_re, one_re]; linarith))
  exact (continuousAt_arg hm).comp (f := fun z : ℂ => 1 - z * c)
    (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))

theorem continuousAt_lifted_harmonic (e : PlaneRay) (ρ u q C : ℝ) {z0 : ℂ} (hz : ‖z0‖ = 1)
    (h1 : z0 ≠ cis (-e.U u)) (h2 : z0 ≠ cis (-e.V u)) :
    ContinuousAt ((e.lifted ρ u).harmonic q C) z0 := by
  have key : ∀ c : ℝ, z0 ≠ cis (-c) → z0 * cis c ≠ 1 := by
    intro c h h'
    refine h ?_
    have h3 : cis c * cis (-c) = 1 := by
      unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
    calc z0 = z0 * (cis c * cis (-c)) := by rw [h3, mul_one]
      _ = cis (-c) := by rw [← mul_assoc, h', one_mul]
  have e1 := continuousAt_argTerm hz (norm_cis (e.U u)) (key _ h1)
  have e2 := continuousAt_argTerm hz (norm_cis (e.V u)) (key _ h2)
  rw [show (e.lifted ρ u).harmonic q C = fun z => C - (-e.U u + ρ * -e.V u / 2) / Real.sqrt q
      - 2 / Real.sqrt q * arg (1 - z * cis (e.U u))
      - ρ / Real.sqrt q * arg (1 - z * cis (e.V u)) from funext (lifted_harmonic e ρ u q C)]
  exact (continuousAt_const.sub (continuousAt_const.mul e1)).sub (continuousAt_const.mul e2)

set_option maxHeartbeats 600000 in
/-- The difference of the means of the times `u` and `s` in the chart of time `s` is bounded by
a constant times the harmonic measure of the arc, uniformly in `u`. -/
theorem chart_bound {p : Seed} (hp : p.good) {e : PlaneRay} {B : ℝ} (he : e.geometricTo B)
    (hco : e.coherentTo B) {s t θ d : ℝ} (hst : s < t) (htB : t ≤ B) (hd : 0 < d)
    (hd1 : d ≤ 1 / 8) {b : ℝ → ℂ} (hbc : Continuous b) (hbm : ∀ x, b x ∈ e.trace s)
    (hbv : ∀ x : ℝ, e.inv s (cpt (θ + x)) = pt (b x))
    (hbl : ∀ x : ℝ, Tendsto (tchart e s θ) (𝓝[{v : ℂ | 0 ≤ v.im}] (x : ℂ)) (𝓝 (b x)))
    {z1 : ℂ} {r : ℝ} (hfar : Disjoint (e.η '' Icc s t) (closedBall z1 r))
    (hball : ∀ v ∈ halfBall d, tchart e s θ v ∈ ball z1 r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Ioc s t, (∀ v ∈ halfBall d, tchart e s θ v ∈ e.exterior u) →
      ∀ v ∈ halfBall (reflRadius d),
        |meanDisc e p u (e.jCoord u (tchart e s θ v))
          - meanDisc e p s (Complex.exp (Complex.I * ((θ : ℂ) + v)))|
            ≤ M * arcMeasure (reflRadius d) v := by
  set d' := reflRadius d with hd'
  have hd'0 : 0 < d' := reflRadius_pos hd
  have hd'16 : d' ≤ d / 16 := reflRadius_le hd
  have hdπ : d ≤ π := by linarith [Real.pi_gt_three]
  have htip : ∀ a ≤ B, reciprocalDisk (e.trace a) a (e.inv a) := fun a ha =>
    ((he.2.2.2 a ha).2.1).1
  have hfs := htip s (hst.le.trans htB)
  have hUc : ContinuousOn e.U (Icc s t) := he.2.1.mono fun a ha => ha.2.trans htB
  obtain ⟨Um, hUm⟩ := isCompact_Icc.exists_bound_of_continuousOn hUc
  have hUm0 : 0 ≤ Um := (norm_nonneg _).trans (hUm s (left_mem_Icc.2 hst.le))
  have hft : (0 : ℝ) ≤ fullTurn := by unfold fullTurn; positivity
  set Hm := |p.C| + (Um + |p.ρ| * (Um + fullTurn) / 2) / Real.sqrt p.q
    + 2 / Real.sqrt p.q * π + |p.ρ| / Real.sqrt p.q * π with hHm
  set Q := 2 * fullTurn + 2 * Um + 2 * d' + 8 * d with hQ
  set M := 2 * Hm + (|p.a| + |p.σ|) * Q + |p.σ| * π + |p.b| * d with hM
  have hHm0 : 0 ≤ Hm := by rw [hHm]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨M, hM0, fun u hu hA => ?_⟩
  have huB : u ≤ B := hu.2.trans htB
  have hsu : s < u := hu.1
  have hfu := htip u huB
  have hUs : |e.U s| ≤ Um := hUm s (left_mem_Icc.2 hst.le)
  have hUu : |e.U u| ≤ Um := hUm u ⟨hsu.le, hu.2⟩
  have hVle : ∀ a ∈ Icc s t, |e.V a| ≤ Um + fullTurn := by
    intro a ha
    have h1 : |e.U a| ≤ Um := hUm a ha
    have h2 := (he.2.2.2 a (ha.2.trans htB)).1
    refine (abs_add_le _ _).trans (add_le_add h1 ?_)
    rw [abs_of_nonneg h2.1]; exact h2.2
  obtain ⟨Φ, hΦd, hΦinj, hΦreal, hΦim, hΦexp, hGF, hΦq⟩ :=
    later_coordinate he hsu huB hd hdπ hA
  set T := (u - s).toNNReal with hT
  set W := (e.inward s).W with hWdef
  have hTr : (T : ℝ) = u - s := Real.coe_toNNReal _ (sub_nonneg.2 hsu.le)
  have hsT : s + (T : ℝ) = u := by rw [hTr]; ring
  have hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)) :=
    IGBlueprint.Lib.N29_1.inward_continuous_to he s T (by rw [hsT]; exact huB)
  set F : ℂ → ℂ := fun v => e.jCoord u (tchart e s θ v) with hF
  set E : ℂ → ℂ := fun v => Complex.exp (Complex.I * ((θ : ℂ) + v)) with hE
  have hFD : ∀ v ∈ halfBall d, F v ∈ D := fun v hv => (jCoord_mem hfu (hA v hv)).1
  have hF0 : ∀ v ∈ halfBall d, F v ≠ 0 := fun v hv => (jCoord_mem hfu (hA v hv)).2
  have hFd : ∀ v ∈ halfBall d, DifferentiableAt ℂ F v := fun v hv =>
    (hasDerivAt_jCoord hfu (hA v hv)).differentiableAt.comp v (differentiableAt_tchart hfs hv.2)
  have hrr := reflected_bounds hd hΦd hΦinj hΦreal (fun z hz hzi => hΦim z ⟨hz, hzi⟩)
  rw [← hd'] at hrr
  obtain ⟨hre, hΦ4⟩ := hrr
  have hd'd : d' ≤ d := by linarith
  have hb' : ball (0 : ℂ) d' ⊆ ball 0 d := ball_subset_ball hd'd
  have hsub : halfBall d' ⊆ halfBall d := halfBall_mono hd'd
  have hrB : ∀ x : ℝ, x ∈ Ioo (-d') d' → (x : ℂ) ∈ ball (0 : ℂ) d' := fun x hx => by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]; exact hx
  -- the derivative of the coordinate at a real point is positive
  have hΦ'im : ∀ x ∈ Ioo (-d') d', (deriv Φ x).im = 0 := fun x hx =>
    deriv_im_zero_of_real hΦd hΦreal (hb' (hrB x hx))
  have hΦ'arg : ∀ x ∈ Ioo (-d') d', arg (deriv Φ x) = 0 := fun x hx =>
    arg_eq_zero_iff.2 ⟨(hre x (hrB x hx)).le, hΦ'im x hx⟩
  have hΦ'c : ∀ x ∈ Ioo (-d') d', ContinuousAt (deriv Φ) x := fun x hx =>
    ((hΦd.analyticOnNhd isOpen_ball).deriv x (hb' (hrB x hx))).continuousAt
  have hΦc : ∀ x ∈ Ioo (-d') d', ContinuousAt Φ x := fun x hx =>
    (hΦd.differentiableAt (isOpen_ball.mem_nhds (hb' (hrB x hx)))).continuousAt
  have hargc : ∀ x ∈ Ioo (-d') d', ContinuousAt (fun v => arg (deriv Φ v)) x := fun x hx =>
    (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (hre x (hrB x hx))))).comp
      (f := deriv Φ) (hΦ'c x hx)
  -- the old point of the chart at a real point which is not sent to zero
  have hold : ∀ x ∈ Ioo (-d') d', b x ≠ 0 → ∃ g : ℝ → ℝ,
      (∀ a ∈ Icc s u, g a + e.U a ∈ Ioo 0 fullTurn) ∧
      e.oldPoint s u (g s + e.U s) (g u + e.U u) ∧
      Tendsto (fun w => F ((d : ℂ) * w)) (𝓝[halfDisk 1] ((x / d : ℝ) : ℂ)) (𝓝[D] cis (g u)) ∧
      Tendsto (fun w : ℂ => (d : ℂ) * w) (𝓝[halfDisk 1] ((x / d : ℝ) : ℂ))
        (𝓝[halfBall d'] (x : ℂ)) ∧
      cis (g u) = Complex.exp (Complex.I * Φ x) ∧ cis (g s) = E x ∧
      (𝓝[halfDisk 1] ((x / d : ℝ) : ℂ)).NeBot := by
    intro x hx hbx
    have hxa : |x| < d' := abs_lt.2 hx
    set x0 := x / d with hx0
    have hdx : d * x0 = x := by rw [hx0]; field_simp
    have hdxc : (d : ℂ) * (x0 : ℂ) = x := by exact_mod_cast hdx
    have hx01 : |x0| < 1 := by
      rw [hx0, abs_div, abs_of_pos hd, div_lt_one hd]; linarith
    have hx0m : x0 ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 hx01
    have hne := IGBlueprint.Lib.N27_5.neBot_halfDisk_one hx0m
    have hmap : ∀ w ∈ halfDisk 1, (d : ℂ) * w ∈ halfBall d := by
      intro w hw
      have h1 : 0 < w.im := hw.1
      have h2 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.2
      refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
      · rw [norm_mul, norm_real, Real.norm_of_nonneg hd.le]
        exact mul_lt_of_lt_one_right hd h2
      · change 0 < ((d : ℂ) * w).im
        rw [im_ofReal_mul]; positivity
    have hmul : ∀ y : ℝ, Tendsto (fun w : ℂ => (d : ℂ) * w) (𝓝[halfDisk 1] (y : ℂ))
        (𝓝 ((d * y : ℝ) : ℂ)) := by
      intro y
      rw [Complex.ofReal_mul]
      exact ((continuous_const_mul (d : ℂ)).tendsto _).mono_left nhdsWithin_le_nhds
    have hbo : IsOpen {y : ℝ | b (d * y) ≠ 0} :=
      isOpen_ne.preimage (hbc.comp (continuous_const.mul continuous_id))
    obtain ⟨δ1, hδ1, hδb⟩ := Metric.isOpen_iff.1 hbo x0 (show b (d * x0) ≠ 0 by rwa [hdx])
    set δ := min δ1 (1 - |x0|) with hδ
    have hδ0 : 0 < δ := lt_min hδ1 (by linarith)
    have hIoo : ∀ y ∈ Ioo (x0 - δ) (x0 + δ), |y - x0| < δ := fun y hy =>
      abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hτex : ∀ y ∈ Ioo (x0 - δ) (x0 + δ), ∃ τ, τ ≤ s ∧ e.η τ = b (d * y) := by
      intro y hy
      have h1 : b (d * y) ≠ 0 := by
        refine hδb ?_
        rw [Metric.mem_ball, Real.dist_eq]
        exact (hIoo y hy).trans_le (min_le_left _ _)
      rcases hbm (d * y) with h | ⟨τ, hτ, h⟩
      · exact absurd h h1
      · exact ⟨τ, hτ, h⟩
    classical
    set τ : ℝ → ℝ := fun y => if h : ∃ τ, τ ≤ s ∧ e.η τ = b (d * y) then h.choose else s with hτdef
    have hτs : ∀ y ∈ Ioo (x0 - δ) (x0 + δ), τ y ≤ s ∧ e.η (τ y) = b (d * y) := by
      intro y hy
      simp only [hτdef, dif_pos (hτex y hy)]
      exact (hτex y hy).choose_spec
    have hx0I : x0 ∈ Ioo (x0 - δ) (x0 + δ) := ⟨by linarith, by linarith⟩
    have hball' : b x ∈ closedBall z1 r := by
      haveI := mem_halfBall_nhds (d := d) (x := x)
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h1 : Tendsto (tchart e s θ) (𝓝[halfBall d] (x : ℂ)) (𝓝 (b x)) :=
        (hbl x).mono_left (nhdsWithin_mono _ fun w hw => show 0 ≤ w.im from le_of_lt hw.2)
      exact isClosed_closedBall.mem_of_tendsto h1
        (eventually_nhdsWithin_of_forall fun w hw => ball_subset_closedBall (hball w hw))
    obtain ⟨g, hgg, hg, hOld⟩ := IGBlueprint.Lib.N27_5.old_coord_to (e := e) he hsu huB
      (f := fun w => tchart e s θ ((d : ℂ) * w)) (z0 := 0)
      (fun w hw => ((differentiableAt_tchart hfs (hmap w hw).2).comp w
        ((differentiableAt_id.const_mul (d : ℂ)))).differentiableWithinAt)
      (fun w hw => by rw [sub_zero]; exact hA _ (hmap w hw))
      (x0 := x0) hδ0
      (fun w hw => by
        refine ⟨hw.2, mem_ball_zero_iff.2 ?_⟩
        have h1 := mem_ball_iff_norm.1 hw.1
        have h2 := norm_le_insert' w (x0 : ℂ)
        rw [norm_real, Real.norm_eq_abs] at h2
        have h3 := min_le_right δ1 (1 - |x0|)
        linarith)
      (fun y hy => by
        have h1 := hIoo y hy
        have h2 := min_le_right δ1 (1 - |x0|)
        have h3 := abs_sub_abs_le_abs_sub y x0
        exact abs_lt.1 (by linarith))
      (τ := τ) (fun y hy => (hτs y hy).1)
      (fun y hy => by
        rw [(hτs y hy).2]
        simp only [sub_zero]
        have h1 : Tendsto (fun w : ℂ => (d : ℂ) * w) (𝓝[halfDisk 1] (y : ℂ))
            (𝓝[{v : ℂ | 0 ≤ v.im}] ((d * y : ℝ) : ℂ)) :=
          tendsto_nhdsWithin_iff.2 ⟨hmul y, eventually_nhdsWithin_of_forall fun w hw =>
            show 0 ≤ ((d : ℂ) * w).im from le_of_lt (hmap w hw).2⟩
        exact (hbl (d * y)).comp h1)
      (fun a ha h => by
        rw [(hτs x0 hx0I).2, hdx] at h
        exact Set.disjoint_left.1 hfar ⟨a, ⟨ha.1, ha.2.trans hu.2⟩, h.symm⟩ hball')
    have htu : Tendsto (fun w => F ((d : ℂ) * w)) (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝[D] cis (g u)) := by
      have h := (hg u (right_mem_Icc.2 hsu.le)).2
      simpa only [sub_zero] using h
    have hts : Tendsto (fun w => e.jCoord s (tchart e s θ ((d : ℂ) * w)))
        (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝[D] cis (g s)) := by
      have h := (hg s (left_mem_Icc.2 hsu.le)).2
      simpa only [sub_zero] using h
    have hmx : Tendsto (fun w : ℂ => (d : ℂ) * w) (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 (x : ℂ)) := by
      have h := hmul x0
      rwa [hdx] at h
    have hmB : Tendsto (fun w : ℂ => (d : ℂ) * w) (𝓝[halfDisk 1] (x0 : ℂ))
        (𝓝[halfBall d'] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hmx, ?_⟩
      filter_upwards [hmx.eventually_mem (isOpen_ball.mem_nhds (hrB x hx)),
        self_mem_nhdsWithin] with w hw hwH
      exact ⟨hw, (hmap w hwH).2⟩
    refine ⟨g, hgg, hOld, htu, hmB, ?_, ?_, hne⟩
    · have h1 : Tendsto (fun w => F ((d : ℂ) * w)) (𝓝[halfDisk 1] (x0 : ℂ))
          (𝓝 (Complex.exp (Complex.I * Φ x))) := by
        have h2 : Tendsto (fun w => Complex.exp (Complex.I * Φ ((d : ℂ) * w)))
            (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 (Complex.exp (Complex.I * Φ x))) :=
          (((hΦc x hx).tendsto.comp hmx).const_mul _).cexp
        exact h2.congr' (eventually_nhdsWithin_of_forall fun w hw => (hΦexp _ (hmap w hw)).symm)
      exact tendsto_nhds_unique (htu.mono_right nhdsWithin_le_nhds) h1
    · have h1 : Tendsto (fun w => e.jCoord s (tchart e s θ ((d : ℂ) * w)))
          (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 (E x)) := by
        have h2 : Tendsto (fun w => E ((d : ℂ) * w)) (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 (E x)) :=
          (((tendsto_const_nhds.add hmx)).const_mul _).cexp
        exact h2.congr' (eventually_nhdsWithin_of_forall fun w hw =>
          (jCoord_tchart hfs (hmap w hw).2).symm)
      exact tendsto_nhds_unique (hts.mono_right nhdsWithin_le_nhds) h1
  -- the logarithm of the derivative
  have hq : ∀ v ∈ halfBall d, logRatio D (radialInv W T) (-(T : ℝ)) (F v)
      = -Complex.I * (Φ v - θ - v) := by
    intro v hv
    have h1 := hΦq v hv
    have h2 : Φ v - θ - v = Complex.I * logRatio D (radialInv W T) (-(T : ℝ)) (F v) := by
      linear_combination h1
    rw [h2, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  obtain ⟨x1, hx1, -, hbx1⟩ := boundary_ne_zero (x := 0) (ε := 1) hfs
    (show d' ≤ π by linarith) hbv hbl ⟨neg_lt_zero.2 hd'0, hd'0⟩ one_pos
  obtain ⟨g1, hg1, hOld1, htu1, hmB1, -, -, hne1⟩ := hold x1 hx1 hbx1
  obtain ⟨hlr, hlJ, -⟩ := IGBlueprint.Lib.N29_1.old_point_log_limits_to he hsu huB hOld1
  simp only [add_sub_cancel_right] at hlr hlJ
  set δ1 := g1 s - g1 u with hδ1
  have hmul1 : Tendsto (fun w : ℂ => (d : ℂ) * w) (𝓝[halfDisk 1] ((x1 / d : ℝ) : ℂ))
      (𝓝 (x1 : ℂ)) := hmB1.mono_right nhdsWithin_le_nhds
  have hev1 : ∀ᶠ w in 𝓝[halfDisk 1] ((x1 / d : ℝ) : ℂ), (d : ℂ) * w ∈ halfBall d' :=
    hmB1.eventually self_mem_nhdsWithin
  have hx1val : θ + x1 - (Φ x1).re = δ1 := by
    haveI := hne1
    have h1 : Tendsto (fun w => logRatio D (radialInv W T) (-(T : ℝ)) (F ((d : ℂ) * w)))
        (𝓝[halfDisk 1] ((x1 / d : ℝ) : ℂ)) (𝓝 ((δ1 : ℂ) * Complex.I)) := hlr.comp htu1
    have h2 : Tendsto (fun w => logRatio D (radialInv W T) (-(T : ℝ)) (F ((d : ℂ) * w)))
        (𝓝[halfDisk 1] ((x1 / d : ℝ) : ℂ)) (𝓝 (-Complex.I * (Φ x1 - θ - x1))) := by
      have h3 : Tendsto (fun w => -Complex.I * (Φ ((d : ℂ) * w) - θ - (d : ℂ) * w))
          (𝓝[halfDisk 1] ((x1 / d : ℝ) : ℂ)) (𝓝 (-Complex.I * (Φ x1 - θ - x1))) :=
        ((((hΦc x1 hx1).tendsto.comp hmul1).sub tendsto_const_nhds).sub hmul1).const_mul _
      exact h3.congr' (hev1.mono fun w hw => (hq _ (hsub hw)).symm)
    have h4 := tendsto_nhds_unique h1 h2
    have h5 := congrArg Complex.im h4
    simp at h5
    linarith
  have hk : ∀ v ∈ halfBall d', (jacobianIntegral W T (F v)).im
      = (θ + v.re - (Φ v).re) - arg (deriv Φ v) := by
    set k : ℂ → ℂ := fun v => jacobianIntegral W T (F v) - (-Complex.I * (Φ v - θ - v))
      + Complex.log (deriv Φ v) with hkdef
    have hslit : ∀ v ∈ halfBall d', deriv Φ v ∈ slitPlane := fun v hv =>
      mem_slitPlane_iff.2 (Or.inl (hre v hv.1))
    have hkd : DifferentiableOn ℂ k (halfBall d') := by
      intro v hv
      have h1 : DifferentiableAt ℂ (fun v => jacobianIntegral W T (F v)) v :=
        (((continuousOn_jacobianIntegral hW).differentiableAt
          (isOpen_ball.mem_nhds (hFD v (hsub hv)))).comp v (hFd v (hsub hv)))
      have h2 : DifferentiableAt ℂ Φ v :=
        hΦd.differentiableAt (isOpen_ball.mem_nhds (hb' hv.1))
      have h3 : DifferentiableAt ℂ (fun v => Complex.log (deriv Φ v)) v :=
        (((hΦd.analyticOnNhd isOpen_ball).deriv v (hb' hv.1)).differentiableAt).clog (hslit v hv)
      exact ((h1.sub (((h2.sub_const _).sub differentiableAt_id).const_mul _)).add
        h3).differentiableWithinAt
    have hk1 : ∀ v ∈ halfBall d', Complex.exp (k v) = 1 := by
      intro v hv
      have hvd := hsub hv
      have hΦv : DifferentiableAt ℂ Φ v :=
        hΦd.differentiableAt (isOpen_ball.mem_nhds (hb' hv.1))
      have hGd : DifferentiableAt ℂ (radialInv W T) (F v) :=
        (radialInv_differentiableOn hW).differentiableAt (isOpen_ball.mem_nhds (hFD v hvd))
      have hnhds : halfBall d ∈ 𝓝 v := (isOpen_halfBall d).mem_nhds hvd
      have h1 : HasDerivAt F (Complex.exp (Complex.I * Φ v) * (Complex.I * deriv Φ v)) v := by
        have h2 := (hΦv.hasDerivAt.const_mul Complex.I).cexp
        exact h2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds hΦexp)
      have h3 : HasDerivAt (fun w => radialInv W T (F w))
          (deriv (radialInv W T) (F v)
            * (Complex.exp (Complex.I * Φ v) * (Complex.I * deriv Φ v))) v :=
        hGd.hasDerivAt.comp v h1
      have h4 : HasDerivAt (fun w => radialInv W T (F w)) (E v * (Complex.I * 1)) v := by
        have h5 := (((hasDerivAt_id v).const_add (θ : ℂ)).const_mul Complex.I).cexp
        exact h5.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds hGF)
      have h6 := h3.unique h4
      have hne : deriv Φ v ≠ 0 := slitPlane_ne_zero (hslit v hv)
      have hEq : E v = Complex.exp (Complex.I * Φ v)
          * Complex.exp (-Complex.I * (Φ v - θ - v)) := by
        rw [← Complex.exp_add]
        simp only [hE]
        congr 1; ring
      have h7 : deriv (radialInv W T) (F v) * deriv Φ v
          = Complex.exp (-Complex.I * (Φ v - θ - v)) := by
        refine mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero (Complex.I * Φ v))
          Complex.I_ne_zero) ?_
        rw [hEq, mul_one] at h6
        linear_combination h6
      simp only [hkdef]
      rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log hne,
        IGBlueprint.Lib.N29_1.exp_jacobianIntegral hW (hFD v hvd), div_mul_eq_mul_div, h7,
        div_self (Complex.exp_ne_zero _)]
    have hk0 : (halfBall d').EqOn (deriv k) 0 := by
      intro v hv
      have hnh : halfBall d' ∈ 𝓝 v := (isOpen_halfBall d').mem_nhds hv
      have h1 := (hkd.differentiableAt hnh).hasDerivAt.cexp
      have h2 : HasDerivAt (fun w => Complex.exp (k w)) 0 v :=
        (hasDerivAt_const v (1 : ℂ)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnh hk1)
      exact (mul_eq_zero.1 (h1.unique h2)).resolve_left (Complex.exp_ne_zero _)
    obtain ⟨c, hc⟩ := (isOpen_halfBall d').exists_is_const_of_deriv_eq_zero
      (convex_halfBall d').isPreconnected hkd hk0
    have hkim : ∀ v ∈ halfBall d', (k v).im
        = (jacobianIntegral W T (F v)).im - (θ + v.re - (Φ v).re) + arg (deriv Φ v) := by
      intro v _
      simp only [hkdef, add_im, sub_im, Complex.log_im]
      simp [Complex.mul_im]
      ring
    have hc0 : c.im = 0 := by
      haveI := hne1
      have h1 : Tendsto (fun w => (jacobianIntegral W T (F ((d : ℂ) * w))).im
            - (θ + ((d : ℂ) * w).re - (Φ ((d : ℂ) * w)).re) + arg (deriv Φ ((d : ℂ) * w)))
          (𝓝[halfDisk 1] ((x1 / d : ℝ) : ℂ))
          (𝓝 (δ1 - (θ + x1 - (Φ x1).re) + 0)) := by
        refine Tendsto.add (Tendsto.sub (hlJ.comp htu1) ?_) ?_
        · exact (tendsto_const_nhds.add ((Complex.continuous_re.tendsto _).comp hmul1)).sub
            ((Complex.continuous_re.tendsto _).comp ((hΦc x1 hx1).tendsto.comp hmul1))
        · have h2 := (hargc x1 hx1).tendsto.comp hmul1
          rw [hΦ'arg x1 hx1] at h2
          exact h2
      have h3 : Tendsto (fun _ : ℂ => c.im) (𝓝[halfDisk 1] ((x1 / d : ℝ) : ℂ))
          (𝓝 (δ1 - (θ + x1 - (Φ x1).re) + 0)) := by
        refine h1.congr' (hev1.mono fun w hw => ?_)
        rw [← hkim _ hw, hc _ hw]
      have h4 := tendsto_nhds_unique tendsto_const_nhds h3
      rw [h4, hx1val, sub_self, add_zero]
    intro v hv
    have h1 := hkim v hv
    rw [hc v hv, hc0] at h1
    linarith
  -- the difference of the means
  set Δ : ℂ → ℝ := fun v => meanDisc e p u (F v) - meanDisc e p s (E v) with hΔ
  have hΔeq : ∀ v ∈ halfBall d', Δ v = (e.lifted p.ρ u).harmonic p.q p.C (F v)
      - (e.lifted p.ρ s).harmonic p.q p.C (E v)
      + (p.σ - p.a) * (θ + v.re - (Φ v).re) - p.σ * arg (deriv Φ v)
      - p.b * ((Φ v).im - v.im) := by
    intro v hv
    have hvd := hsub hv
    obtain ⟨hQe, hLe⟩ := IGBlueprint.Lib.N21_2Fin.extLogs_step_to he s T
      (by rw [hsT]; exact huB) (F v) (hFD v hvd)
    rw [hsT] at hQe hLe
    have hGv : radialInv (e.inward s).W T (F v) = E v := hGF v hvd
    rw [hGv] at hQe hLe
    have hq' : logRatio D (radialInv (e.inward s).W T) (-(T : ℝ)) (F v)
        = -Complex.I * (Φ v - θ - v) := hq v hvd
    have hQe' : extQ e u (F v) = extQ e s (E v) - (-Complex.I * (Φ v - θ - v)) - (T : ℂ) := by
      rw [← hq']; exact hQe
    have hLe' : extL e u (F v) = extL e s (E v) - jacobianIntegral W T (F v) - (T : ℂ) := hLe
    have hQr : (-Complex.I * (Φ v - θ - v)).re = (Φ v).im - v.im := by
      simp [Complex.mul_re]
    have hQi : (-Complex.I * (Φ v - θ - v)).im = θ + v.re - (Φ v).re := by
      simp [Complex.mul_im]; ring
    have hTu : (T : ℝ) = u - s := hTr
    simp only [hΔ, meanDisc]
    rw [hQe', hLe']
    simp only [sub_im, sub_re, ofReal_im, hQr, hQi, hk v hv,
      show ((T : ℂ)).im = 0 from rfl, hTu, ofReal_re]
    ring
  have hΔharm : InnerProductSpace.HarmonicOnNhd Δ (halfBall d') := by
    intro v hv
    have hvd := hsub hv
    have hFa : AnalyticAt ℂ F v :=
      (DifferentiableOn.analyticOnNhd (fun w hw => (hFd w hw).differentiableWithinAt)
        (isOpen_halfBall d)) v hvd
    have hEa : AnalyticAt ℂ E v := by
      have : Differentiable ℂ E := by simp only [hE]; fun_prop
      exact this.analyticAt v
    have hEB : E v ∈ ball (0 : ℂ) 1 := (chartArg_mem hv.2).1
    exact (IGBlueprint.Lib.N80GreenDisk.harmonicAt_comp (harmonicOnNhd_meanDisc hfu p (F v)
      (hFD v hvd)) hFa).sub (IGBlueprint.Lib.N80GreenDisk.harmonicAt_comp
      (harmonicOnNhd_meanDisc hfs p (E v) hEB) hEa)
  have hΔb : ∀ v ∈ halfBall d', |Δ v| ≤ M := by
    intro v hv
    have hvd := hsub hv
    rw [hΔeq v hv]
    have h1 := abs_lifted_harmonic_le e p.ρ u p.q p.C (F v) hUu (hVle u ⟨hsu.le, hu.2⟩)
    have h2 := abs_lifted_harmonic_le e p.ρ s p.q p.C (E v) hUs
      (hVle s (left_mem_Icc.2 hst.le))
    rw [← hHm] at h1 h2
    have hQv : |θ + v.re - (Φ v).re| ≤ Q := by
      have a1 : |δ1| ≤ 2 * fullTurn + 2 * Um := by
        have c1 := hg1 s (left_mem_Icc.2 hsu.le)
        have c2 := hg1 u (right_mem_Icc.2 hsu.le)
        have c3 := abs_le.1 hUs
        have c4 := abs_le.1 hUu
        rw [hδ1, abs_le]
        constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2]
      have a2 : |v.re - x1| ≤ 2 * d' := by
        have c1 := (abs_re_le_norm v).trans_lt (mem_ball_zero_iff.1 hv.1)
        have c2 : |x1| < d' := abs_lt.2 hx1
        refine (abs_sub _ _).trans ?_
        linarith
      have a3 : |(Φ v).re - (Φ x1).re| ≤ 8 * d := by
        have c1 := hΦ4 v hv.1
        have c2 := hΦ4 x1 (hrB x1 hx1)
        rw [← sub_re]
        refine (abs_re_le_norm _).trans ?_
        have c3 := norm_sub_le_norm_sub_add_norm_sub (Φ v) (Φ 0) (Φ x1)
        rw [norm_sub_rev (Φ 0)] at c3
        linarith
      have a4 : θ + v.re - (Φ v).re = δ1 + (v.re - x1) - ((Φ v).re - (Φ x1).re) := by
        rw [← hx1val]; ring
      rw [a4, hQ]
      refine (abs_sub _ _).trans ?_
      have := abs_add_le δ1 (v.re - x1)
      linarith
    have him : |(Φ v).im - v.im| ≤ d := by
      have c1 := hΦim v hvd
      have c2 := (abs_im_le_norm v).trans_lt (mem_ball_zero_iff.1 hvd.1)
      rw [abs_of_pos (show 0 < v.im from hv.2)] at c2
      rw [abs_le]; constructor <;> linarith [c1.1, c1.2]
    have m1 : |(p.σ - p.a) * (θ + v.re - (Φ v).re)| ≤ (|p.a| + |p.σ|) * Q := by
      rw [abs_mul]
      refine mul_le_mul ?_ hQv (abs_nonneg _) (by positivity)
      rw [add_comm]; exact abs_sub _ _
    have m2 : |p.σ * arg (deriv Φ v)| ≤ |p.σ| * π := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (abs_nonneg _)
    have m3 : |p.b * ((Φ v).im - v.im)| ≤ |p.b| * d := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left him (abs_nonneg _)
    refine (abs_sub _ _).trans (le_trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) m1)) m2))
      m3) ?_)
    rw [hM]; linarith
  -- the finitely many exceptional points of the diameter
  have hsubs : ∀ c : ℂ, {x : ℝ | x ∈ Ioo (-d') d' ∧ Complex.exp (Complex.I * Φ x) = c}.Subsingleton := by
    rintro c x ⟨hx, hxc⟩ y ⟨hy, hyc⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hxc.trans hyc.symm)
    have h1 : Φ x = Φ y + (n : ℂ) * (2 * π) := by
      refine mul_left_cancel₀ Complex.I_ne_zero ?_
      linear_combination hn
    have h2 : (Φ x).re - (Φ y).re = (n : ℝ) * (2 * π) := by
      have := congrArg Complex.re h1
      simp [Complex.mul_re] at this
      linarith
    have h3 : |(Φ x).re - (Φ y).re| ≤ 1 := by
      have c1 := hΦ4 x (hrB x hx)
      have c2 := hΦ4 y (hrB y hy)
      rw [← sub_re]
      refine (abs_re_le_norm _).trans ?_
      have c3 := norm_sub_le_norm_sub_add_norm_sub (Φ x) (Φ 0) (Φ y)
      rw [norm_sub_rev (Φ 0)] at c3
      linarith
    have hn0 : n = 0 := by
      rw [h2, abs_mul, abs_of_pos Real.two_pi_pos] at h3
      have h5 : |(n : ℝ)| < 1 := by
        nlinarith [Real.pi_gt_three, abs_nonneg (n : ℝ)]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
    rw [hn0] at h1
    simp only [Int.cast_zero, zero_mul, add_zero] at h1
    have h4 := hΦinj (hb' (hrB x hx)) (hb' (hrB y hy)) h1
    exact_mod_cast h4
  have hsubs' : ∀ c : ℂ, {x : ℝ | x ∈ Ioo (-d') d' ∧ E x = c}.Subsingleton := by
    rintro c x ⟨hx, hxc⟩ y ⟨hy, hyc⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hxc.trans hyc.symm)
    have h1 : (x : ℂ) = y + (n : ℂ) * (2 * π) := by
      refine mul_left_cancel₀ Complex.I_ne_zero ?_
      linear_combination hn
    have h2 : x - y = (n : ℝ) * (2 * π) := by
      have := congrArg Complex.re h1
      simp [Complex.mul_re] at this
      linarith
    have h3 : |x - y| ≤ 1 := by
      have c1 : |x| < d' := abs_lt.2 hx
      have c2 : |y| < d' := abs_lt.2 hy
      refine (abs_sub _ _).trans ?_
      linarith
    have hn0 : n = 0 := by
      rw [h2, abs_mul, abs_of_pos Real.two_pi_pos] at h3
      have h5 : |(n : ℝ)| < 1 := by
        nlinarith [Real.pi_gt_three, abs_nonneg (n : ℝ)]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
    rw [hn0] at h2
    simp only [Int.cast_zero, zero_mul] at h2
    linarith
  set bad : Set ℝ := {x | x ∈ Ioo (-d') d' ∧ Complex.exp (Complex.I * Φ x) = cis (-e.U u)}
    ∪ {x | x ∈ Ioo (-d') d' ∧ Complex.exp (Complex.I * Φ x) = cis (-e.V u)}
    ∪ {x | x ∈ Ioo (-d') d' ∧ E x = cis (-e.U s)}
    ∪ {x | x ∈ Ioo (-d') d' ∧ E x = cis (-e.V s)} with hbad
  have hbadf : bad.Finite :=
    (((hsubs _).finite.union (hsubs _).finite).union (hsubs' _).finite).union (hsubs' _).finite
  have hgood : ∀ x ∈ Ioo (-d') d', x ∉ bad →
      Complex.exp (Complex.I * Φ x) ≠ cis (-e.U u) ∧ Complex.exp (Complex.I * Φ x) ≠ cis (-e.V u) ∧
      E x ≠ cis (-e.U s) ∧ E x ≠ cis (-e.V s) := fun x hx h =>
    ⟨fun c => h (Or.inl (Or.inl (Or.inl ⟨hx, c⟩))), fun c => h (Or.inl (Or.inl (Or.inr ⟨hx, c⟩))),
      fun c => h (Or.inl (Or.inr ⟨hx, c⟩)), fun c => h (Or.inr ⟨hx, c⟩)⟩
  have hΦn : ∀ x ∈ Ioo (-d') d', ‖Complex.exp (Complex.I * Φ x)‖ = 1 := by
    intro x hx
    have h1 : (Φ x).im = 0 := hΦreal _ (hb' (hrB x hx)) (by simp)
    rw [Complex.norm_exp]
    simp [Complex.mul_re, h1]
  have hEn : ∀ x : ℝ, ‖E x‖ = 1 := fun x => by
    simp only [hE]
    rw [norm_exp_chartArg]; simp
  have hEc : Continuous E := by simp only [hE]; fun_prop
  set δf : ℝ → ℝ := fun x => (e.lifted p.ρ u).harmonic p.q p.C (Complex.exp (Complex.I * Φ x))
    - (e.lifted p.ρ s).harmonic p.q p.C (E x) + (p.σ - p.a) * (θ + x - (Φ x).re) with hδf
  have hlim : ∀ x ∈ Ioo (-d') d', x ∉ bad →
      Tendsto Δ (𝓝[halfBall d'] (x : ℂ)) (𝓝 (δf x)) := by
    intro x hx hxb
    obtain ⟨g1', g2, g3, g4⟩ := hgood x hx hxb
    have hΦx : (Φ x).im = 0 := hΦreal _ (hb' (hrB x hx)) (by simp)
    have hc1 : ContinuousAt (fun v => (e.lifted p.ρ u).harmonic p.q p.C
        (Complex.exp (Complex.I * Φ v))) x :=
      (continuousAt_lifted_harmonic e p.ρ u p.q p.C (hΦn x hx) g1' g2).comp
        (f := fun v => Complex.exp (Complex.I * Φ v)) ((hΦc x hx).const_mul _).cexp
    have hc2 : ContinuousAt (fun v => (e.lifted p.ρ s).harmonic p.q p.C (E v)) x :=
      (continuousAt_lifted_harmonic e p.ρ s p.q p.C (hEn x) g3 g4).comp (f := E)
        hEc.continuousAt
    have hc3 : ContinuousAt (fun v : ℂ => θ + v.re - (Φ v).re) x :=
      (continuousAt_const.add Complex.continuous_re.continuousAt).sub
        (Complex.continuous_re.continuousAt.comp (hΦc x hx))
    have hc4 : ContinuousAt (fun v : ℂ => (Φ v).im - v.im) x :=
      (Complex.continuous_im.continuousAt.comp (hΦc x hx)).sub
        Complex.continuous_im.continuousAt
    have hc : ContinuousAt (fun v => (e.lifted p.ρ u).harmonic p.q p.C
          (Complex.exp (Complex.I * Φ v)) - (e.lifted p.ρ s).harmonic p.q p.C (E v)
          + (p.σ - p.a) * (θ + v.re - (Φ v).re) - p.σ * arg (deriv Φ v)
          - p.b * ((Φ v).im - v.im)) x :=
      ((((hc1.sub hc2).add (continuousAt_const.mul hc3)).sub
        (continuousAt_const.mul (hargc x hx))).sub (continuousAt_const.mul hc4))
    have hv := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := halfBall d'))
    have hval : δf x = (e.lifted p.ρ u).harmonic p.q p.C (Complex.exp (Complex.I * Φ x))
        - (e.lifted p.ρ s).harmonic p.q p.C (E x) + (p.σ - p.a) * (θ + (x : ℂ).re - (Φ x).re)
        - p.σ * arg (deriv Φ x) - p.b * ((Φ x).im - (x : ℂ).im) := by
      simp only [hδf, hΦ'arg x hx, hΦx, ofReal_re, ofReal_im]
      ring
    rw [hval]
    refine hv.congr' (eventually_nhdsWithin_of_forall fun v hv' => ?_)
    rw [hΔeq v hv', show F v = Complex.exp (Complex.I * Φ v) from hΦexp v (hsub hv')]
  have hzero : ∀ x ∈ Ioo (-d') d', x ∉ bad → b x ≠ 0 → δf x = 0 := by
    intro x hx hxb hbx
    obtain ⟨g1', g2, g3, g4⟩ := hgood x hx hxb
    obtain ⟨g, hgg, hOld, htu, hmB, hgu, hgs, hne⟩ := hold x hx hbx
    haveI := hne
    have hcut : ∀ a ∈ Icc s u, cis (g a) ≠ cis (-e.V a) → g a + e.U a ≠ e.cut a := by
      intro a _ hf h
      refine hf ?_
      have h1 : g a = -(e.V a) + ((1 : ℤ) : ℝ) * fullTurn := by
        unfold PlaneRay.cut at h
        unfold PlaneRay.V
        push_cast; linarith
      rw [h1, IGBlueprint.Lib.N26_1.cis_add_int_fullTurn]
    have hper := IGBlueprint.Lib.N29_1.old_bank_mean_persistence_to hp he hsu huB
      (fun a c hac hcu => hco a c hac (hcu.trans huB)) hOld
      (hcut s (left_mem_Icc.2 hsu.le) (hgs ▸ g4)) (hcut u (right_mem_Icc.2 hsu.le) (hgu ▸ g2))
      (by rw [add_sub_cancel_right]; exact ⟨hgs ▸ g3, hgs ▸ g4⟩)
      (by rw [add_sub_cancel_right]; exact ⟨hgu ▸ g1', hgu ▸ g2⟩)
    rw [add_sub_cancel_right] at hper
    have h1 := hper.comp htu
    have h2 := (hlim x hx hxb).comp hmB
    have h3 : Tendsto (Δ ∘ fun w : ℂ => (d : ℂ) * w) (𝓝[halfDisk 1] ((x / d : ℝ) : ℂ)) (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [hmB.eventually self_mem_nhdsWithin] with w hw
      have h4 : radialInv (e.inward s).W (u - s).toNNReal (F ((d : ℂ) * w))
          = E ((d : ℂ) * w) := hGF _ (hsub hw)
      simp only [Function.comp_apply, hΔ]
      rw [h4]
    exact tendsto_nhds_unique h2 h3
  have hzero' : ∀ x ∈ Ioo (-d') d', x ∉ bad → δf x = 0 := by
    intro x hx hxb
    have hΦx := hgood x hx hxb
    have hcont : ContinuousAt δf x := by
      have hΦr : ContinuousAt (fun y : ℝ => Φ y) x :=
        (hΦc x hx).comp (f := fun y : ℝ => (y : ℂ)) Complex.continuous_ofReal.continuousAt
      have hc1 : ContinuousAt (fun y : ℝ => (e.lifted p.ρ u).harmonic p.q p.C
          (Complex.exp (Complex.I * Φ y))) x :=
        (continuousAt_lifted_harmonic e p.ρ u p.q p.C (hΦn x hx) hΦx.1 hΦx.2.1).comp
          (f := fun y : ℝ => Complex.exp (Complex.I * Φ y)) (hΦr.const_mul _).cexp
      have hc2 : ContinuousAt (fun y : ℝ => (e.lifted p.ρ s).harmonic p.q p.C (E y)) x :=
        (continuousAt_lifted_harmonic e p.ρ s p.q p.C (hEn x) hΦx.2.2.1 hΦx.2.2.2).comp
          (f := fun y : ℝ => E y) (hEc.comp Complex.continuous_ofReal).continuousAt
      exact (hc1.sub hc2).add (continuousAt_const.mul ((continuousAt_const.add
        continuousAt_id).sub (Complex.continuous_re.continuousAt.comp hΦr)))
    have hfreq : ∃ᶠ y in 𝓝 x, δf y = 0 := by
      have hopen : ∀ᶠ y in 𝓝 x, y ∈ Ioo (-d') d' ∧ y ∉ bad := by
        have h1 : IsOpen (Ioo (-d') d' \ bad) := isOpen_Ioo.sdiff hbadf.isClosed
        exact h1.mem_nhds ⟨hx, hxb⟩
      refine Metric.nhds_basis_ball.frequently_iff.2 fun ε hε => ?_
      obtain ⟨ε', hε', hsubε⟩ := Metric.eventually_nhds_iff.1 hopen
      obtain ⟨y, -, hyx, hby⟩ := boundary_ne_zero (x := x) (ε := min ε ε') hfs
        (show d' ≤ π by linarith) hbv hbl hx (lt_min hε hε')
      have hy := hsubε (show dist y x < ε' by
        rw [Real.dist_eq]; exact hyx.trans_le (min_le_right _ _))
      exact ⟨y, by rw [Metric.mem_ball, Real.dist_eq]; exact hyx.trans_le (min_le_left _ _),
        hzero y hy.1 hy.2 hby⟩
    have h1 : Tendsto δf (𝓝 x ⊓ 𝓟 {y | δf y = 0}) (𝓝 (δf x)) := hcont.mono_left inf_le_left
    have h2 : (𝓝 x ⊓ 𝓟 {y | δf y = 0}).NeBot := frequently_mem_iff_neBot.1 hfreq
    have h3 : Tendsto δf (𝓝 x ⊓ 𝓟 {y | δf y = 0}) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_inf_principal.2 (Eventually.of_forall fun y hy => hy.symm))
    exact tendsto_nhds_unique h1 h3
  -- the barrier
  have hE0 : ∀ x : ℝ, x ∈ Ioo (-d') d' → x ∉ hbadf.toFinset →
      Tendsto Δ (𝓝[halfBall d'] (x : ℂ)) (𝓝 0) := by
    intro x hx hxb
    rw [Set.Finite.mem_toFinset] at hxb
    have h := hlim x hx hxb
    rwa [hzero' x hx hxb] at h
  intro v hv
  have h1 := harmonic_le_arcMeasure hd'0 hM0 hΔharm (fun w hw => (abs_le.1 (hΔb w hw)).2)
    hbadf.toFinset hE0 v hv
  have h2 := harmonic_le_arcMeasure (h := -Δ) (M := M) hd'0 hM0 hΔharm.neg
    (fun w hw => by
      have := (abs_le.1 (hΔb w hw)).1
      simp only [Pi.neg_apply]; linarith) hbadf.toFinset
    (fun x hx hxb => by
      have h := (hE0 x hx hxb).neg
      rwa [neg_zero] at h) v hv
  simp only [Pi.neg_apply] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

theorem isCompact_trace {e : PlaneRay} {t : ℝ} (h0 : Tendsto e.η atBot (𝓝 0))
    (hc : ContinuousOn e.η (Iic t)) : IsCompact (e.trace t) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_trace e t h0 hc) ?_
  obtain ⟨a, ha⟩ := eventually_atBot.1 (h0.eventually_mem (ball_mem_nhds (0 : ℂ) one_pos))
  have h1 : IsCompact (e.η '' Icc a t) :=
    isCompact_Icc.image_of_continuousOn (hc.mono fun x hx => hx.2)
  refine ((isBounded_ball (x := (0 : ℂ)) (r := 1)).union h1.isBounded).subset ?_
  rintro z (rfl | ⟨τ, hτ, rfl⟩)
  · exact Or.inl (mem_ball_self one_pos)
  · rcases le_total τ a with h | h
    · exact Or.inl (ha τ h)
    · exact Or.inr ⟨τ, ⟨h, hτ⟩, rfl⟩

theorem far_preconnected {R : ℝ} (hR : 0 < R) : IsPreconnected {z : ℂ | R < ‖z‖} := by
  have h : {z : ℂ | R < ‖z‖} = Complex.exp '' {w : ℂ | Real.log R < w.re} := by
    ext z
    constructor
    · intro hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 (hR.trans hz)
      refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
      show Real.log R < (Complex.log z).re
      rw [Complex.log_re]
      exact Real.log_lt_log hR hz
    · rintro ⟨w, hw, rfl⟩
      show R < ‖Complex.exp w‖
      rw [Complex.norm_exp]
      calc R = Real.exp (Real.log R) := (Real.exp_log hR).symm
        _ < Real.exp w.re := Real.exp_lt_exp.2 hw
  rw [h]
  exact (convex_halfSpace_re_gt _).isPreconnected.image _ Complex.continuous_exp.continuousOn

/-- A connected set which goes to infinity and misses `K` is in the unbounded component. -/
theorem subset_unbounded {K A : Set ℂ} {R : ℝ} (hR : 0 < R) (hA : IsPreconnected A)
    (hfar : {z : ℂ | R < ‖z‖} ⊆ A) (hdis : ∀ z ∈ A, z ∉ K) : A ⊆ pt ⁻¹' unboundedComp K := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hcl : pole ∈ closure (pt '' A) := by
    have h1 : Tendsto pt (cocompact ℂ) (𝓝 pole) := by
      have h2 := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [coclosedCompact_eq_cocompact] at h2
      exact h2
    haveI : (cocompact ℂ).NeBot := inferInstance
    refine mem_closure_of_tendsto h1 ?_
    have h3 : ∀ᶠ z : ℂ in cocompact ℂ, R < ‖z‖ :=
      tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop R)
    exact h3.mono fun z hz => ⟨z, hfar hz, rfl⟩
  have h4 : IsPreconnected (insert pole (pt '' A)) :=
    (hA.image _ hpt.continuousOn).subset_closure (subset_insert _ _)
      (insert_subset hcl subset_closure)
  have h5 : insert pole (pt '' A) ⊆ (pt '' K)ᶜ := by
    rintro x (rfl | ⟨a, ha, rfl⟩) ⟨k, hk, h⟩
    · exact OnePoint.coe_ne_infty k h
    · have hka : k = a := OnePoint.coe_injective h
      exact hdis a ha (hka ▸ hk)
  intro z hz
  exact h4.subset_connectedComponentIn (mem_insert _ _) h5 (mem_insert_of_mem _ ⟨z, hz, rfl⟩)

/-- A point of the exterior stays there for a short time. -/
theorem exterior_right {e : PlaneRay} {s t : ℝ} (hst : s < t)
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) (h0 : Tendsto e.η atBot (𝓝 0))
    (hc : ContinuousOn e.η (Iic t)) {z : ℂ} (hz : z ∈ e.exterior s) :
    ∃ u, s < u ∧ u ≤ t ∧ z ∈ e.exterior u := by
  obtain ⟨R0, hR0⟩ := (isCompact_trace h0 hc).isBounded.subset_closedBall 0
  set R := max R0 1 with hRdef
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have htr : ∀ u ≤ t, e.trace u ⊆ closedBall 0 R := by
    intro u hu y hy
    refine closedBall_subset_closedBall (le_max_left _ _) (hR0 ?_)
    rcases hy with h | ⟨τ, hτ, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨τ, le_trans hτ hu, h⟩
  have hfar : ∀ u ≤ t, ∀ y : ℂ, R < ‖y‖ → y ∉ e.trace u := by
    intro u hu y hy h
    exact absurd (mem_closedBall_zero_iff.1 (htr u hu h)) (not_le.2 hy)
  obtain ⟨z2, hz2⟩ : ∃ z2 : ℂ, R < ‖z2‖ := ⟨((R + 1 : ℝ) : ℂ), by
    rw [norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩
  have hz2e : z2 ∈ e.exterior s :=
    subset_unbounded (K := e.trace s) hR (far_preconnected hR) subset_rfl
      (fun y hy => hfar s hst.le y hy) hz2
  have hlift : ∀ y ∈ e.exterior s, ∃ v : ℂ, 0 < v.im ∧ tchart e s 0 v = y := by
    intro y hy
    obtain ⟨h1, h2⟩ := jCoord_mem hf hy
    have h2' : e.jCoord s y ≠ 0 := h2
    have h3 : ‖e.jCoord s y‖ < 1 := mem_ball_zero_iff.1 h1
    refine ⟨-Complex.I * Complex.log (e.jCoord s y), ?_, ?_⟩
    · have : (-Complex.I * Complex.log (e.jCoord s y)).im = -Real.log ‖e.jCoord s y‖ := by
        simp [Complex.mul_im, Complex.log_re]
      rw [this]
      exact neg_pos.2 (Real.log_neg (norm_pos_iff.2 h2') h3)
    · unfold tchart
      have h4 : Complex.I * (((0 : ℝ) : ℂ) + -Complex.I * Complex.log (e.jCoord s y))
          = Complex.log (e.jCoord s y) := by
        rw [ofReal_zero, zero_add, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      rw [h4, Complex.exp_log h2']
      exact chart_jCoord hf hy
  obtain ⟨v1, hv1, e1⟩ := hlift z hz
  obtain ⟨v2, hv2, e2⟩ := hlift z2 hz2e
  have hseg : segment ℝ v1 v2 ⊆ {v : ℂ | 0 < v.im} :=
    (convex_halfSpace_im_gt 0).segment_subset hv1 hv2
  set γ : Set ℂ := tchart e s 0 '' segment ℝ v1 v2 with hγ
  have hγc : IsCompact γ := by
    have h1 : IsCompact (segment ℝ v1 v2) := by
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    exact h1.image_of_continuousOn fun v hv =>
      (differentiableAt_tchart hf (hseg hv)).continuousAt.continuousWithinAt
  have hγp : IsPreconnected γ :=
    (convex_segment v1 v2).isPreconnected.image _ fun v hv =>
      (differentiableAt_tchart hf (hseg hv)).continuousAt.continuousWithinAt
  have hγe : ∀ y ∈ γ, y ∉ e.trace s := by
    rintro _ ⟨v, hv, rfl⟩
    exact exterior_subset_outside hf (tchart_mem hf (hseg hv))
  have htip : e.η s ∈ e.trace s := Or.inr ⟨s, le_refl s, rfl⟩
  obtain ⟨ε, hε, hεγ⟩ := Metric.isOpen_iff.1 hγc.isClosed.isOpen_compl (e.η s)
    (fun h => hγe _ h htip)
  have hcs : ContinuousWithinAt e.η (Icc s t) s :=
    (hc s hst.le).mono fun x hx => hx.2
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 hcs ε hε
  set u := min t (s + δ / 2) with hu
  have hsu : s < u := lt_min hst (by linarith)
  have hut : u ≤ t := min_le_left _ _
  refine ⟨u, hsu, hut, ?_⟩
  have hγu : ∀ y ∈ γ, y ∉ e.trace u := by
    rintro y hy (h | ⟨τ, hτ, rfl⟩)
    · exact hγe y hy (Or.inl h)
    · rcases le_or_gt τ s with h | h
      · exact hγe _ hy (Or.inr ⟨τ, h, rfl⟩)
      · have hτu : τ ≤ u := hτ
        have h1 : τ ≤ s + δ / 2 := hτu.trans (min_le_right _ _)
        have h2 : dist τ s < δ := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
        exact hεγ (mem_ball.2 (hcont ⟨h.le, hτu.trans hut⟩ h2)) hy
  have hz2γ : z2 ∈ γ := ⟨v2, right_mem_segment ℝ v1 v2, e2⟩
  have hA : IsPreconnected (γ ∪ {y : ℂ | R < ‖y‖}) :=
    IsPreconnected.union z2 hz2γ hz2 hγp (far_preconnected hR)
  exact subset_unbounded (K := e.trace u) hR hA subset_union_right
    (fun y hy => hy.elim (hγu y) (hfar u hut y)) (Or.inl ⟨v1, left_mem_segment ℝ v1 v2, e1⟩)

/-- Lemma B: the mean at a later time has the same boundary values on the old trace, away from
the later path. -/
theorem tail_bank_values {p : Seed} (hp : p.good) {e : PlaneRay} {B : ℝ} (hg : e.geometricTo B)
    (hc : e.coherentTo B) {s t : ℝ} (hst : s < t) (htB : t ≤ B) (hbt : e.hasBanks p t)
    (z1 : ℂ) {r : ℝ} (hfar : Disjoint (e.η '' Icc s t) (closedBall z1 r)) :
    ∀ w ∈ e.trace s ∩ ball z1 r,
      Tendsto (fun z => e.mean p t z - e.mean p s z) (𝓝[(e.trace s)ᶜ] w) (𝓝 0) := by
  rintro w ⟨hws, hwr⟩
  have htip : ∀ a ≤ B, reciprocalDisk (e.trace a) a (e.inv a) := fun a ha =>
    ((hg.2.2.2 a ha).2.1).1
  have hfs := htip s (hst.le.trans htB)
  have hft := htip t htB
  have hηt : ContinuousOn e.η (Iic t) := hg.2.2.1.mono fun a ha => le_trans ha htB
  have hηs : ContinuousOn e.η (Iic s) := hηt.mono fun a ha => le_trans ha hst.le
  have hKs : IsClosed (pt '' e.trace s) :=
    ((isCompact_trace hg.1 hηs).image OnePoint.continuous_coe).isClosed
  have hanti := IGBlueprint.Lib.N21_2.plane_exterior_antitone e
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun F hF => ?_
  have hFw : (F : Filter ℂ) ≤ 𝓝 w := hF.trans nhdsWithin_le_nhds
  have hFs : ∀ᶠ z in (F : Filter ℂ), z ∉ e.trace s := hF self_mem_nhdsWithin
  rcases F.em (fun z => z ∈ e.exterior s) with hex | hex
  swap
  · refine tendsto_const_nhds.congr' (hex.mono fun z hz => ?_)
    have hzt : z ∉ e.exterior t := fun h => hz (hanti hst.le h)
    simp only [PlaneRay.mean, if_neg hz, if_neg hzt, sub_self]
  obtain ⟨ζ, -, hζ⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
    (F.map (e.jCoord s)) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact hex.mono fun z hz => ball_subset_closedBall (jCoord_mem hfs hz).1)
  have hFζ : Tendsto (e.jCoord s) F (𝓝 ζ) := by
    rwa [Ultrafilter.coe_map] at hζ
  obtain ⟨hζ1, hζw⟩ := IGBlueprint.Lib.N27_5.coord_cluster (e := e) (u := s) hfs
    (l := (F : Filter ℂ)) (F := e.jCoord s) (z := id) (y := w) (ζ := ζ) hex
    (Eventually.of_forall fun _ => rfl) hFζ hFw
    (fun h => exterior_subset_outside hfs h hws)
  set θ := arg ζ with hθ
  have hζθ : Complex.exp (Complex.I * (θ : ℂ)) = ζ := by
    have h := norm_mul_exp_arg_mul_I ζ
    rw [hζ1, ofReal_one, one_mul] at h
    rw [mul_comm]; exact h
  obtain ⟨b, hbc, hbm, hbv, hbl⟩ := tchart_boundary (θ := θ) hfs hKs
  have hb0 : b 0 = w := by
    have h1 := hbv 0
    have h2 : cpt (θ + 0) = pt ζ := by
      rw [add_zero, ← hζθ]
      unfold cpt cis
      rw [mul_comm]
    rw [h2, hζw] at h1
    exact (OnePoint.coe_injective h1).symm
  obtain ⟨d, hd, hd1, hball⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 8 ∧
      ∀ v ∈ halfBall d, tchart e s θ v ∈ ball z1 r := by
    have h1 := hbl 0
    rw [ofReal_zero, hb0] at h1
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1
      (h1.eventually (isOpen_ball.mem_nhds hwr))
    refine ⟨min δ (1 / 8), lt_min hδ (by norm_num), min_le_right _ _, fun v hv => ?_⟩
    exact h2 ⟨ball_subset_ball (min_le_left _ _) hv.1, le_of_lt (show 0 < v.im from hv.2)⟩
  obtain ⟨M, hM0, hM⟩ := chart_bound hp hg hc hst htB hd hd1 hbc hbm hbv hbl hfar hball
  set d' := reflRadius d with hd'
  have hd'0 : 0 < d' := reflRadius_pos hd
  have hd'd : d' ≤ d := (reflRadius_le hd).trans (by linarith)
  set A : Set ℂ := tchart e s θ '' halfBall d with hAdef
  have hAp : IsPreconnected A :=
    (convex_halfBall d).isPreconnected.image _ fun v hv =>
      (differentiableAt_tchart hfs hv.2).continuousAt.continuousWithinAt
  have hAs : A ⊆ e.exterior s := by
    rintro _ ⟨v, hv, rfl⟩; exact tchart_mem hfs hv.2
  have hAr : A ⊆ ball z1 r := by
    rintro _ ⟨v, hv, rfl⟩; exact hball v hv
  have hAt : ∀ u ≤ t, ∀ a ∈ A, a ∉ e.trace u := by
    intro u hu a ha h
    have hns : a ∉ e.trace s := exterior_subset_outside hfs (hAs ha)
    rcases h with h | ⟨τ, hτ, rfl⟩
    · exact hns (Or.inl h)
    · rcases le_or_gt τ s with h | h
      · exact hns (Or.inr ⟨τ, h, rfl⟩)
      · exact Set.disjoint_left.1 hfar ⟨τ, ⟨h.le, le_trans hτ hu⟩, rfl⟩
          (ball_subset_closedBall (hAr ha))
  set v : ℂ → ℂ := fun z => -Complex.I * Complex.log (e.jCoord s z * Complex.exp (-(Complex.I * θ)))
    with hv
  have hvF : Tendsto v F (𝓝 0) := by
    have h1 : Tendsto (fun z => e.jCoord s z * Complex.exp (-(Complex.I * θ))) F (𝓝 1) := by
      have h2 := hFζ.mul_const (Complex.exp (-(Complex.I * θ)))
      have h3 : ζ * Complex.exp (-(Complex.I * θ)) = 1 := by
        rw [← hζθ, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rwa [h3] at h2
    have h4 := ((continuousAt_clog one_mem_slitPlane).tendsto.comp h1).const_mul (-Complex.I)
    rwa [Complex.log_one, mul_zero] at h4
  have hgood : ∀ᶠ z in (F : Filter ℂ), v z ∈ halfBall d' ∧ tchart e s θ (v z) = z ∧
      e.jCoord s z = Complex.exp (Complex.I * ((θ : ℂ) + v z)) := by
    filter_upwards [hex, hvF.eventually_mem (ball_mem_nhds (0 : ℂ) hd'0)] with z hz hzv
    obtain ⟨h1, h2⟩ := jCoord_mem hfs hz
    have h2' : e.jCoord s z ≠ 0 := h2
    have h3 : ‖e.jCoord s z‖ < 1 := mem_ball_zero_iff.1 h1
    have hne : e.jCoord s z * Complex.exp (-(Complex.I * θ)) ≠ 0 :=
      mul_ne_zero h2' (Complex.exp_ne_zero _)
    have hexp : Complex.exp (Complex.I * ((θ : ℂ) + v z)) = e.jCoord s z := by
      have h4 : Complex.I * ((θ : ℂ) + v z)
          = Complex.I * θ + Complex.log (e.jCoord s z * Complex.exp (-(Complex.I * θ))) := by
        simp only [hv]
        rw [mul_add, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      rw [h4, Complex.exp_add, Complex.exp_log hne, mul_left_comm, ← Complex.exp_add,
        add_neg_cancel, Complex.exp_zero, mul_one]
    refine ⟨⟨hzv, ?_⟩, ?_, hexp.symm⟩
    · show 0 < (v z).im
      have h5 := norm_exp_chartArg θ (v z)
      rw [hexp] at h5
      have h6 : Real.exp (-(v z).im) < 1 := h5 ▸ h3
      have h7 := Real.exp_lt_one_iff.1 h6
      linarith
    · unfold tchart
      rw [hexp]
      exact chart_jCoord hfs hz
  have hbound : ∀ᶠ z in (F : Filter ℂ),
      ‖e.mean p t z - e.mean p s z‖ ≤ M * arcMeasure d' (v z) := by
    filter_upwards [hgood, hex] with z hz hzs
    obtain ⟨hvz, htz, hjz⟩ := hz
    have hzA : z ∈ A := ⟨v z, halfBall_mono hd'd hvz, htz⟩
    have hms : e.mean p s z = meanDisc e p s (Complex.exp (Complex.I * ((θ : ℂ) + v z))) := by
      rw [IGBlueprint.Lib.N27_5.mean_eq_meanDisc hfs hzs, hjz]
    have hkey : ∀ u ∈ Ioc s t, (A ⊆ e.exterior u) →
        |e.extMean p u z - e.mean p s z| ≤ M * arcMeasure d' (v z) := by
      intro u hu hAu
      have hzu : z ∈ e.exterior u := hAu hzA
      have h1 := hM u hu (fun y hy => hAu ⟨y, hy, rfl⟩) (v z) hvz
      rw [htz] at h1
      have h2 : e.extMean p u z = meanDisc e p u (e.jCoord u z) := by
        rw [← IGBlueprint.Lib.N27_5.mean_eq_meanDisc (htip u (hu.2.trans htB)) hzu]
        simp only [PlaneRay.mean, if_pos hzu]
      rw [h2, hms]
      exact h1
    rw [Real.norm_eq_abs]
    by_cases hzt : z ∈ e.exterior t
    · have hAe := exterior_dichotomy (e := e) hAp (hAt t le_rfl) hzA hzt
      have h1 := hkey t ⟨hst, le_rfl⟩ hAe
      have h2 : e.mean p t z = e.extMean p t z := by simp only [PlaneRay.mean, if_pos hzt]
      rwa [h2]
    · have hzT : z ∉ e.trace t := hAt t le_rfl z hzA
      have hlim := hbt.2 z ⟨hzT, hzt⟩
      have hbdd : BddAbove {a | z ∈ e.exterior a} :=
        ⟨t, fun a ha => le_of_lt (not_le.1 fun h => hzt (hanti h ha))⟩
      have hsl : s < e.loss z := by
        obtain ⟨u, h1, -, h3⟩ := exterior_right hst hfs hg.1 hηt hzs
        exact h1.trans_le (le_csSup hbdd h3)
      have hlt : e.loss z ≤ t :=
        csSup_le ⟨s, hzs⟩ fun a ha => le_of_lt (not_le.1 fun h => hzt (hanti h ha))
      refine le_of_tendsto ((hlim.sub_const (e.mean p s z)).abs) ?_
      filter_upwards [Ioo_mem_nhdsLT hsl] with u hu
      have hzu : z ∈ e.exterior u := by
        obtain ⟨a, ha, hua⟩ := exists_lt_of_lt_csSup ⟨s, hzs⟩ hu.2
        exact hanti hua.le ha
      have hut : u ≤ t := hu.2.le.trans hlt
      exact hkey u ⟨hu.1, hut⟩ (exterior_dichotomy (e := e) hAp (hAt u hut) hzA hzu)
  refine squeeze_zero_norm' hbound ?_
  have h1 : Tendsto v F (𝓝[QuantumZipper.H] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hvF, hgood.mono fun z hz => hz.1.2⟩
  have h2 := ((tendsto_arcMeasure_zero hd'0).comp h1).const_mul M
  rwa [mul_zero] at h2

end IGBlueprint.PrintedIV.Tail
