import MoT.S04L4E

/-!
# 13.W, part A: deterministic facts on the fields

* `abs_hp_sub`: with the same Brownian motions the radial paths with drifts `d` and `0` differ by at most `|d| |x|`.
* `continuous_dil`: the test of a fixed distribution in the chart `z ↦ e^T z` is continuous in `T`.
* `tendsto_field`: the fields converge on tests if radial paths and places converge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13W

open MoT.Anc S04L4

/-! ## The radial paths -/

theorem sqrt_sub_le {a b s : ℝ} (hs : 0 ≤ s) : √(a ^ 2 + s) ≤ √(b ^ 2 + s) + |a - b| := by
  have h0 := Real.sqrt_nonneg (b ^ 2 + s)
  have h1 : √(b ^ 2 + s) ^ 2 = b ^ 2 + s := Real.sq_sqrt (by positivity)
  have h2 : |b| ≤ √(b ^ 2 + s) := Real.abs_le_sqrt (by linarith)
  have h3 := abs_nonneg (a - b)
  have h4 : b * (a - b) ≤ |b| * |a - b| := by rw [← abs_mul]; exact le_abs_self _
  have h5 := mul_le_mul_of_nonneg_right h2 h3
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  nlinarith [sq_abs (a - b)]

theorem abs_condPos_sub {v : ℝ} (hv : 0 ≤ v) (d : ℝ) (b : Fin 3 → HalfPath) (t : ℝ≥0) : |condPos v d b t - condPos v 0 b t| ≤ |d| * t := by
  have hs : 0 ≤ v * b 1 t ^ 2 + v * b 2 t ^ 2 := by positivity
  have e : ∀ a : ℝ, √(a ^ 2 + v * b 1 t ^ 2 + v * b 2 t ^ 2) = √(a ^ 2 + (v * b 1 t ^ 2 + v * b 2 t ^ 2)) := fun a => by rw [add_assoc]
  have hd : |d * (t : ℝ)| = |d| * t := by rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg t)]
  unfold condPos
  rw [e, e, abs_sub_le_iff]
  constructor
  · have := sqrt_sub_le (a := √v * b 0 t + d * t) (b := √v * b 0 t + 0 * t) hs
    rw [show √v * b 0 t + d * t - (√v * b 0 t + 0 * t) = d * t by ring, hd] at this
    linarith
  · have := sqrt_sub_le (a := √v * b 0 t + 0 * t) (b := √v * b 0 t + d * t) hs
    rw [show √v * b 0 t + 0 * t - (√v * b 0 t + d * t) = -(d * t) by ring, abs_neg, hd] at this
    linarith

theorem abs_hp_sub {v : ℝ} (hv : 0 ≤ v) (d : ℝ) (b : TwoSided) (x : ℝ) : |two (hp v d b) x - two (hp v 0 b) x| ≤ |d| * |x| := by
  have e : two (hp v d b) x - two (hp v 0 b) x =
      d * (x.toNNReal : ℝ) - (condPos v d b.2.1 (-x).toNNReal - condPos v 0 b.2.1 (-x).toNNReal) := by
    show (0 + √v * b.1 x.toNNReal + d * (x.toNNReal : ℝ) - condPos v d b.2.1 (-x).toNNReal) -
      (0 + √v * b.1 x.toNNReal + 0 * (x.toNNReal : ℝ) - condPos v 0 b.2.1 (-x).toNNReal) = _
    ring
  have h1 := abs_condPos_sub hv d b.2.1 (-x).toNNReal
  rw [e]
  rcases le_total 0 x with hx | hx
  · rw [Real.toNNReal_of_nonpos (neg_nonpos.2 hx), NNReal.coe_zero, mul_zero] at h1
    rw [Real.toNNReal_of_nonpos (neg_nonpos.2 hx), abs_nonpos_iff.1 h1, sub_zero, Real.coe_toNNReal x hx, abs_mul]
  · rw [Real.coe_toNNReal _ (neg_nonneg.2 hx)] at h1
    rw [Real.toNNReal_of_nonpos hx, NNReal.coe_zero, mul_zero, zero_sub, abs_neg, abs_of_nonpos hx]
    exact h1

/-! ## The lateral field on a test, as a function of the place -/

/-- The push of the test `φ` by the dilation `e^t`; `t` is complex only for the use of a library lemma. -/
def psh (φ : ℂ → ℝ) (t w : ℂ) : ℝ := Real.exp (-(2 * t.re)) * φ ((Real.exp (-t.re) : ℝ) * w)

theorem contDiff_psh (φ : HTest) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (psh φ)) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℂ × ℂ => ((Real.exp (-p.1.re) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp h1.neg.exp
  exact (contDiff_const.mul h1).neg.exp.mul (φ.contDiff.comp (h2.mul contDiff_snd))

theorem psh_push (φ : HTest) (T : ℝ) : Lib.N21_2Fin.IsPush (mulChart (Real.exp T)) hWin φ (psh φ T) := by
  have hz : ∀ w : ℂ, ((Real.exp T : ℝ) : ℂ) * (((Real.exp (-T) : ℝ) : ℂ) * w) = w := fun w => by
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp
  have hz' : ∀ w : ℂ, ((Real.exp (-T) : ℝ) : ℂ) * (((Real.exp T : ℝ) : ℂ) * w) = w := fun w => by
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp
  refine ⟨fun y hy => ?_, fun z _ => ?_⟩
  · have h : ((Real.exp (-T) : ℝ) : ℂ) * y ∉ points hWin := fun h => hy ⟨_, h, hz y⟩
    show Real.exp (-(2 * T)) * φ (((Real.exp (-T) : ℝ) : ℂ) * y) = 0
    rw [image_eq_zero_of_notMem_tsupport fun ht => h (φ.tsupport_subset ht), mul_zero]
  · have hd : deriv (mulChart (Real.exp T)) z = Real.exp T := by
      show deriv (fun z : ℂ => ((Real.exp T : ℝ) : ℂ) * z) z = _
      simp
    show Real.exp (-(2 * T)) * φ (((Real.exp (-T) : ℝ) : ℂ) * (((Real.exp T : ℝ) : ℂ) * z)) * _ = _
    rw [hz', hd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos T), ← Real.exp_nat_mul, mul_right_comm, ← Real.exp_add]
    simp

/-- **The test of a fixed distribution is continuous in the chart.** -/
theorem continuous_dil (Y : HField) (φ : HTest) : Continuous fun T : ℝ => dil hWin T Y φ := by
  rw [continuous_iff_continuousAt]
  intro T₀
  let S := Metric.closedBall T₀ 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K : Compacts ℂ := ⟨(fun p : ℝ × ℂ => ((Real.exp p.1 : ℝ) : ℂ) * p.2) '' (S ×ˢ tsupport (φ : ℂ → ℝ)),
    ((isCompact_closedBall _ _).prod φ.hasCompactSupport.isCompact).image (by fun_prop)⟩
  have hKU : (K : Set ℂ) ⊆ points hWin := by
    rintro _ ⟨⟨T, z⟩, ⟨-, hz⟩, rfl⟩
    exact (conf_mul_half (Real.exp_pos T)).maps (φ.tsupport_subset hz)
  have hs : ∀ x : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (psh φ ((x : ℝ) : ℂ)) := fun x =>
    (contDiff_psh φ).comp (contDiff_const.prodMk contDiff_id)
  have hK : ∀ x : S, ∀ y ∉ (K : Set ℂ), psh φ ((x : ℝ) : ℂ) y = 0 := by
    intro x y hy
    show Real.exp _ * φ (((Real.exp (-(x : ℝ)) : ℝ) : ℂ) * y) = 0
    rw [image_eq_zero_of_notMem_tsupport fun ht => hy ⟨((x : ℝ), _), ⟨x.2, ht⟩, ?_⟩, mul_zero]
    show ((Real.exp (x : ℝ) : ℝ) : ℂ) * (((Real.exp (-(x : ℝ)) : ℝ) : ℂ) * y) = y
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp
  have hD : ∀ i : ℕ, Continuous fun p : S × ℂ => iteratedFDeriv ℝ i (psh φ ((p.1 : ℝ) : ℂ)) p.2 := fun i =>
    (LQGMetric.continuous_iteratedFDeriv_snd (contDiff_psh φ) i).comp
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  have hc := LQGMetric.continuous_testFamK K (fun (x : S) => psh φ ((x : ℝ) : ℂ)) hs hK hD
  let F : S → HTest := fun x => TestFunction.ofSupportedInCLM ℝ hKU (LQGMetric.testFamK K _ hs hK x)
  have hF : Continuous F := (TestFunction.ofSupportedInCLM ℝ hKU).continuous.comp hc
  have e : (fun x : S => dil hWin (x : ℝ) Y φ) = fun x => Y (F x) := by
    funext x
    have hf := conf_mul_half (Real.exp_pos (x : ℝ))
    have hp : Lib.N21_2Fin.IsPush (mulChart (Real.exp (x : ℝ))) hWin φ (F x) := psh_push φ x
    show S03F1.comp hWin _ Y φ = _
    unfold S03F1.comp
    rw [hp.apply hf.diff hf.inj hf.maps continuousOn_const]
    simp
  have h2 : Continuous fun x : S => dil hWin (x : ℝ) Y φ := by
    rw [e]; exact (map_continuous Y).comp hF
  exact (continuousOn_iff_continuous_domRestrict.2 h2).continuousAt (Metric.closedBall_mem_nhds _ one_pos)

/-! ## The radial part on a test -/

theorem tendsto_radial {X : ℕ → C(ℝ, ℝ)} {X₀ : C(ℝ, ℝ)} {c T : ℕ → ℝ} {T₀ : ℝ} (hX : ∀ n x, |X n x - X₀ x| ≤ c n * |x|)
    (hc : Tendsto c atTop (𝓝 0)) (hT : Tendsto T atTop (𝓝 T₀)) (φ : HTest) :
    Tendsto (fun n => ∫ z, X n (T n + Real.log ‖z‖) * φ z) atTop (𝓝 (∫ z, X₀ (T₀ + Real.log ‖z‖) * φ z)) := by
  have hlog : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (tsupport (φ : ℂ → ℝ)) := by
    refine ContinuousOn.log continuous_norm.continuousOn fun z hz => norm_ne_zero_iff.2 fun h => ?_
    have h1 : 0 < z.im := φ.tsupport_subset hz
    simp [h] at h1
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn hlog
  set R := |T₀| + 1 + |M|
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn X₀.continuous.continuousOn
  have hmeas : ∀ n, AEStronglyMeasurable (fun z : ℂ => X n (T n + Real.log ‖z‖) * φ z) volume := fun n =>
    (((X n).continuous.measurable.comp ((Real.measurable_log.comp measurable_norm).const_add _)).mul φ.continuous.measurable).aestronglyMeasurable
  have hT' : ∀ᶠ n in atTop, |T n| ≤ |T₀| + 1 := (hT.abs.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  have hsum : ∀ᶠ n in atTop, ∀ z ∈ tsupport (φ : ℂ → ℝ), |T n + Real.log ‖z‖| ≤ R := hT'.mono fun n h z hz =>
    (abs_add_le _ _).trans (add_le_add h ((hM z hz).trans (le_abs_self M)))
  refine tendsto_integral_filter_of_dominated_convergence (fun z => (B + R) * ‖φ z‖) (Eventually.of_forall hmeas) ?_
    ((int_mass φ).norm.const_mul _) (ae_of_all _ fun z => ?_)
  · filter_upwards [hsum, hc.eventually_lt_const zero_lt_one] with n h1 h2
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h3 := h1 z hz
      have h4 := hB _ (abs_le.1 h3)
      have h5 := (hX n (T n + Real.log ‖z‖)).trans (mul_le_mul h2.le h3 (abs_nonneg _) zero_le_one)
      rw [Real.norm_eq_abs] at h4 ⊢
      have h6 := abs_add_le (X n (T n + Real.log ‖z‖) - X₀ (T n + Real.log ‖z‖)) (X₀ (T n + Real.log ‖z‖))
      rw [sub_add_cancel] at h6
      linarith
    · rw [image_eq_zero_of_notMem_tsupport hz]; simp
  · refine Tendsto.mul_const _ ?_
    have hx : Tendsto (fun n => T n + Real.log ‖z‖) atTop (𝓝 (T₀ + Real.log ‖z‖)) := hT.add_const _
    have h1 := (X₀.continuous.tendsto _).comp hx
    have h2 : Tendsto (fun n => X n (T n + Real.log ‖z‖) - X₀ (T n + Real.log ‖z‖)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => hX n _) ?_
      simpa using hc.mul hx.abs
    simpa using h2.add h1

/-- **The fields, seen from places which converge, converge on every test.** -/
theorem tendsto_field (γ : ℝ) {X : ℕ → C(ℝ, ℝ)} {X₀ : C(ℝ, ℝ)} {c T : ℕ → ℝ} {T₀ : ℝ} (hX : ∀ n x, |X n x - X₀ x| ≤ c n * |x|)
    (hc : Tendsto c atTop (𝓝 0)) (hT : Tendsto T atTop (𝓝 T₀)) (h : ∀ n, Tme (X n)) (h0 : Tme X₀) (Y : HField) (φ : HTest) :
    Tendsto (fun n => radField γ (shR (T n, 0, X n)) (dil hWin (T n) Y) φ) atTop
      (𝓝 (radField γ (shR (T₀, 0, X₀)) (dil hWin T₀ Y) φ)) := by
  rw [radField_apply γ (h0.shR T₀ 0)]
  simp only [fun n => radField_apply γ ((h n).shR (T n) 0) (dil hWin (T n) Y) φ]
  refine (((continuous_dil Y φ).tendsto T₀).comp hT).add (Tendsto.sub_const ?_ _)
  have h1 := tendsto_radial hX hc hT φ
  have e : ∀ (f : C(ℝ, ℝ)) (T : ℝ), (∫ z, shR (T, 0, f) (Real.log ‖z‖) * φ z) = ∫ z, f (T + Real.log ‖z‖) * φ z := fun f T => by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show (f (T + Real.log ‖z‖) - 0) * φ z = _
    rw [sub_zero]
  simp only [e]; exact h1

end MoT.S13W
