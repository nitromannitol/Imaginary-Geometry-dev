import IGBlueprint.Lib.N76_1FinRefl
import MoT.S03F1B
import MoT.S10BrA

/-!
# S10, comparison, part a: the edge averages

`edT s t`: the test of `SrfMeas` for the edge at `t` and scale `ε = e^{-s}` (`atScale edgeBump t s`).
Smoothness, support, joint continuity of `(s,t) ↦ h (edT s t)`, and the law `η` of the density as an affine
image of one fixed probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsAdmissibleH Hbar neumannH kernelCov)
open scoped NNReal ENNReal Real Distributions

namespace MoT.S10

theorem edgeBump_eq (z : ℂ) : edgeBump z = radialMollifier (4 * (z - Complex.I / 2)) /
    ∫ w : ℂ, radialMollifier (4 * (w - Complex.I / 2)) := rfl

theorem rm_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) radialMollifier :=
  Lib.N76_1ReadBasics.radial_mollifier_smooth

theorem rm_nonneg (z : ℂ) : 0 ≤ radialMollifier z := by
  unfold radialMollifier; split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem edgeBump_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) edgeBump := by
  unfold edgeBump
  exact (rm_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _

theorem edgeBump_nonneg (z : ℂ) : 0 ≤ edgeBump z :=
  div_nonneg (rm_nonneg _) (integral_nonneg fun _ => rm_nonneg _)

theorem edgeBump_zero {z : ℂ} (hz : 1 / 4 ≤ ‖z - Complex.I / 2‖) : edgeBump z = 0 := by
  have h : ¬ ‖4 * (z - Complex.I / 2)‖ < 1 := by
    rw [norm_mul, not_lt]; norm_num; linarith
  rw [edgeBump_eq, radialMollifier, ite_eq_right h, zero_div]

theorem edgeBump_integral : ∫ z, edgeBump z = 1 := by
  have h : 0 < ∫ w : ℂ, radialMollifier (4 * (w - Complex.I / 2)) := by
    have h1 : ∫ w : ℂ, radialMollifier (4 * (w - Complex.I / 2)) = ∫ w : ℂ, radialMollifier (4 * w) :=
      integral_sub_right_eq_self (fun w : ℂ => radialMollifier (4 * w)) (Complex.I / 2)
    have h2 := Measure.integral_comp_smul (volume : Measure ℂ) radialMollifier (4 : ℝ)
    have h3 : ∀ w : ℂ, (4 : ℝ) • w = 4 * w := fun w => by rw [Complex.real_smul]; norm_num
    simp only [h3] at h2
    rw [h1, h2]
    exact smul_pos (by positivity) Lib.N76_1ReadBasics.radial_mollifier_normalizer
  simp_rw [edgeBump_eq]
  rw [integral_div, div_self h.ne']

/-! ## The test -/

/-- The edge test at `t`, scale `e^{-s}`. -/
def edT (s t : ℝ) : HTest := asTest hWin (atScale edgeBump (t : ℂ) s)

theorem atScale_zero {s t : ℝ} {y : ℂ}
    (hy : 1 / 4 * Real.exp (-s) ≤ ‖y - (t + (Real.exp (-s) / 2 : ℝ) * Complex.I)‖) :
    atScale edgeBump (t : ℂ) s y = 0 := by
  have hp := Real.exp_pos s
  have he : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have hec : (Real.exp (-s) : ℂ) * (Real.exp s : ℂ) = 1 := by exact_mod_cast he
  unfold atScale
  rw [edgeBump_zero, mul_zero]
  have e : (Real.exp s : ℂ) * (y - t) - Complex.I / 2 =
      (Real.exp s : ℂ) * (y - (t + (Real.exp (-s) / 2 : ℝ) * Complex.I)) := by
    push_cast at hec ⊢
    linear_combination (Complex.I / 2) * hec
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  nlinarith

theorem atScale_smooth (s t : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (atScale edgeBump (t : ℂ) s) := by
  unfold atScale
  exact contDiff_const.mul (edgeBump_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

/-- The support of the edge density. -/
def edK (s t : ℝ) : Set ℂ :=
  Metric.closedBall ((t : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) (1 / 4 * Real.exp (-s))

theorem atScale_off {s t : ℝ} {y : ℂ} (hy : y ∉ edK s t) : atScale edgeBump (t : ℂ) s y = 0 := by
  refine atScale_zero ?_
  unfold edK at hy
  rw [mem_closedBall_iff_norm, not_le] at hy
  exact hy.le

theorem edK_im {s t : ℝ} {y : ℂ} (hy : y ∈ edK s t) : 1 / 4 * Real.exp (-s) ≤ y.im := by
  have h := mem_closedBall_iff_norm.1 hy
  have h1 := (Complex.abs_im_le_norm _).trans h
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero] at h1
  linarith [(abs_le.1 h1).1]

theorem edK_norm {s t : ℝ} {y : ℂ} (hy : y ∈ edK s t) : ‖y - t‖ ≤ 3 / 4 * Real.exp (-s) := by
  have h := mem_closedBall_iff_norm.1 hy
  have h2 : ‖((Real.exp (-s) / 2 : ℝ) : ℂ) * Complex.I‖ = Real.exp (-s) / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by have := Real.exp_pos (-s); positivity)]
  calc ‖y - t‖ = ‖(y - (t + (Real.exp (-s) / 2 : ℝ) * Complex.I)) + (Real.exp (-s) / 2 : ℝ) * Complex.I‖ := by
        ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ 3 / 4 * Real.exp (-s) := by rw [h2]; linarith

theorem atScale_tsupport (s t : ℝ) : tsupport (atScale edgeBump (t : ℂ) s) ⊆ edK s t := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  by_contra h
  exact hx (atScale_off h)

theorem edT_coe (s t : ℝ) (y : ℂ) : edT s t y = atScale edgeBump (t : ℂ) s y := by
  refine asTest_coe (atScale_smooth s t) ((isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) (atScale_tsupport s t)) (fun z hz => ?_) y
  show 0 < z.im
  have := edK_im (atScale_tsupport s t hz)
  have := Real.exp_pos (-s)
  linarith

theorem edT_nonneg (s t : ℝ) (y : ℂ) : 0 ≤ edT s t y := by
  rw [edT_coe]; exact mul_nonneg (sq_nonneg _) (edgeBump_nonneg _)

/-! ## Joint continuity -/

/-- The family as a function of `p = t + i s`. -/
def edF (p y : ℂ) : ℝ := atScale edgeBump (p.re : ℂ) p.im y

theorem edF_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry edF) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℂ × ℂ => Real.exp q.1.im :=
    Real.contDiff_exp.comp (Complex.imCLM.contDiff.comp contDiff_fst)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℂ × ℂ => ((q.1.re : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_fst)
  have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℂ × ℂ => ((Real.exp q.1.im : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp h1
  exact (h1.pow 2).mul (edgeBump_smooth.comp (h3.mul (contDiff_snd.sub h2)))

theorem continuous_ed (h : HField) : Continuous fun p : ℝ × ℝ => h (edT p.1 p.2) := by
  -- as a function of `p = t + i s`, near each point
  have key : Continuous fun p : ℂ => h (edT p.im p.re) := by
    rw [continuous_iff_continuousAt]
    intro p₀
    let S := Metric.closedBall p₀ 1
    have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    set m := 1 / 4 * Real.exp (-(p₀.im + 1)) with hm
    set M := |p₀.re| + 1 + Real.exp (-(p₀.im - 1)) with hM
    have hKc : IsCompact (Metric.closedBall (0 : ℂ) M ∩ {z : ℂ | m ≤ z.im}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    let K : TopologicalSpace.Compacts ℂ := ⟨_, hKc⟩
    have hKH : (K : Set ℂ) ⊆ (hWin : Set ℂ) := fun z hz => by
      show 0 < z.im
      have h1 : m ≤ z.im := hz.2
      have : 0 < m := by rw [hm]; positivity
      linarith
    have hs : ∀ x : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (edF (x : ℂ)) := fun x => atScale_smooth _ _
    have hK : ∀ x : S, ∀ y ∉ (K : Set ℂ), edF (x : ℂ) y = 0 := by
      intro x y hy
      refine atScale_off fun hy' => hy ?_
      have hx : ‖(x : ℂ) - p₀‖ ≤ 1 := mem_closedBall_iff_norm.1 x.2
      have h1 := abs_le.1 ((Complex.abs_im_le_norm _).trans hx)
      have h2 := abs_le.1 ((Complex.abs_re_le_norm _).trans hx)
      rw [Complex.sub_im] at h1; rw [Complex.sub_re] at h2
      have e1 : Real.exp (-(p₀.im + 1)) ≤ Real.exp (-(x : ℂ).im) := Real.exp_le_exp.2 (by linarith)
      have e2 : Real.exp (-(x : ℂ).im) ≤ Real.exp (-(p₀.im - 1)) := Real.exp_le_exp.2 (by linarith)
      refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
      · have h3 := edK_norm hy'
        have h4 : ‖y‖ ≤ ‖y - ((x : ℂ).re : ℂ)‖ + |(x : ℂ).re| := by
          have := norm_add_le (y - ((x : ℂ).re : ℂ)) ((x : ℂ).re : ℂ)
          rwa [sub_add_cancel, Complex.norm_real] at this
        have h5 : |(x : ℂ).re| ≤ |p₀.re| + 1 := by
          rw [abs_le]
          constructor
          · linarith [neg_abs_le p₀.re]
          · linarith [le_abs_self p₀.re]
        have := Real.exp_pos (-(x : ℂ).im)
        rw [hM]; linarith
      · show m ≤ y.im
        have := edK_im hy'
        rw [hm]; linarith
    have hD : ∀ i : ℕ, Continuous fun p : S × ℂ => iteratedFDeriv ℝ i (edF (p.1 : ℂ)) p.2 := fun i =>
      (LQGMetric.continuous_iteratedFDeriv_snd edF_smooth i).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    have hc := LQGMetric.continuous_testFamK K (fun x : S => edF (x : ℂ)) hs hK hD
    have hc2 : Continuous fun x : S => h (TestFunction.ofSupportedIn hKH
        (LQGMetric.testFamK K (fun x : S => edF (x : ℂ)) hs hK x)) :=
      (h.continuous.comp (TestFunction.continuous_ofSupportedIn hKH)).comp hc
    have he : (fun x : S => h (TestFunction.ofSupportedIn hKH
        (LQGMetric.testFamK K (fun x : S => edF (x : ℂ)) hs hK x))) =
        S.domRestrict fun p : ℂ => h (edT p.im p.re) := by
      funext x
      show _ = h (edT (x : ℂ).im (x : ℂ).re)
      congr 1
      ext y
      rw [edT_coe]
      rfl
    rw [he, ← continuousOn_iff_continuous_domRestrict] at hc2
    exact hc2.continuousAt (Metric.closedBall_mem_nhds _ one_pos)
  have hc : Continuous fun p : ℝ × ℝ => (⟨p.2, p.1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp continuous_swap
  exact key.comp hc

theorem measurable_ed : Measurable fun q : (ℝ × ℝ) × HField => q.2 (edT q.1.1 q.1.2) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun (p : ℝ × ℝ) (h : HField) => h (edT p.1 p.2))
    (fun h => continuous_ed h) (fun p => S03F1.measurable_eval _)

end MoT.S10
