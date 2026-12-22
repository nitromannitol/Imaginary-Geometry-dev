import IGBlueprint.Lib.N28_2FinPerDef
import IGBlueprint.Lib.N25_6FinBnk
import IGBlueprint.Lib.N4_6

/-!
# Node 28.2, piece P1: the bank tests on the two base intervals of the middle cap

`bank_ae`: the zero boundary field with the mean of a word has the boundary height of the word on a base
interval without marks. `bankVal_shift`: a constant moves the boundary value.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.BankTest (bankFun tsupport_bankFun integral_bankFun)

/-- A bump with integral one in an interval. -/
structure Bump (ψ : ℝ → ℝ) : Prop where
  sm : smoothReal ψ
  cs : HasCompactSupport ψ
  nn : ∀ x, 0 ≤ ψ x
  one : (∫ x, ψ x) = 1

theorem bump_Ioo {a b : ℝ} (h : a < b) : Bump (bumpIn (Ioo a b)) ∧ tsupport (bumpIn (Ioo a b)) ⊆ Ioo a b := by
  let c : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  have h1 := Classical.epsilon_spec (p := fun f : ℝ → ℝ => smoothReal f ∧ HasCompactSupport f ∧
    tsupport f ⊆ Ioo a b ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1)
    ⟨c.normed volume, c.contDiff_normed (n := ⊤), c.hasCompactSupport_normed, by
      rw [c.tsupport_normed_eq, Real.closedBall_eq_Icc]
      intro y hy
      have h1 : (a + b) / 2 - (b - a) / 4 ≤ y := hy.1
      have h2 : y ≤ (a + b) / 2 + (b - a) / 4 := hy.2
      exact ⟨by linarith, by linarith⟩, c.nonneg_normed, c.integral_normed⟩
  exact ⟨⟨h1.1, h1.2.1, h1.2.2.2.1, h1.2.2.2.2⟩, h1.2.2.1⟩

section Tests

variable {ψ : ℝ → ℝ}

theorem bankFun_nonneg (h : Bump ψ) (n : ℕ) (z : ℂ) : 0 ≤ bankFun ψ n z :=
  mul_nonneg (mul_nonneg (h.nn _) (by positivity)) (N26_6.bumpIn_spec.2.2.2.1 _)

/-- The bank functions are supported near the support of the bump, above the line. -/
theorem support_bankFun (h : Bump ψ) {A : Set ℂ} (hA : ∀ x ∈ tsupport ψ, A ∈ 𝓝[H] (x : ℂ)) :
    ∀ᶠ n in atTop, tsupport (bankFun ψ n) ⊆ A := by
  let K := Complex.ofReal '' tsupport ψ
  let W := {z : ℂ | ∃ r > 0, ball z r ∩ H ⊆ A}
  have hK : IsCompact K := h.cs.image Complex.continuous_ofReal
  have hWo : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun z ⟨r, hr, h1⟩ => ?_
    refine mem_of_superset (ball_mem_nhds z (show 0 < r / 2 by positivity)) fun w hw => ?_
    refine ⟨r / 2, by positivity, fun v hv => h1 ⟨?_, hv.2⟩⟩
    exact mem_ball.2 ((dist_triangle v w z).trans_lt (by linarith [mem_ball.1 hv.1, mem_ball.1 hw]))
  have hKW : K ⊆ W := by
    rintro z ⟨x, hx, rfl⟩
    exact Metric.mem_nhdsWithin_iff.1 (hA x hx)
  obtain ⟨r, hr, hrcov⟩ := hK.exists_thickening_subset_open hWo hKW
  have hpower : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hpower.eventually (eventually_lt_nhds hr)] with n hsmall
  intro z hz
  obtain ⟨hre, him⟩ := tsupport_bankFun ψ n hz
  have hband := N26_6.bumpIn_spec.2.2.1 him
  have hd : 0 < (2 : ℝ) ^ n := by positivity
  have hy : 0 < z.im := pos_of_mul_pos_right (by linarith [hband.1]) hd.le
  have hy' : z.im ≤ ((2 : ℝ) ^ n)⁻¹ := by
    rw [← one_div, le_div_iff₀ hd]
    nlinarith [hband.2]
  have hdist : dist z (z.re : ℂ) = z.im := by
    rw [dist_eq_norm, show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I from Complex.ext (by simp) (by simp),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, Complex.norm_I, mul_one]
  have hzW : z ∈ W := hrcov (mem_thickening_iff.2 ⟨z.re, ⟨z.re, hre, rfl⟩, by rw [hdist]; exact hy'.trans_lt hsmall⟩)
  obtain ⟨δ, hδ, h1⟩ := hzW
  exact h1 ⟨mem_ball_self hδ, hy⟩

theorem compact_bankFun (h : Bump ψ) (n : ℕ) : HasCompactSupport (bankFun ψ n) := by
  have hK : IsCompact (tsupport ψ ×ˢ Icc (0 : ℝ) 1) := h.cs.prod isCompact_Icc
  refine (hK.image (f := fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) (by fun_prop)).of_isClosed_subset
    (isClosed_tsupport _) fun z hz => ?_
  obtain ⟨hre, him⟩ := tsupport_bankFun ψ n hz
  have hband := N26_6.bumpIn_spec.2.2.1 him
  have hd : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hy : 0 < z.im := pos_of_mul_pos_right (by linarith [hband.1]) (by positivity : (0 : ℝ) ≤ 2 ^ n)
  exact ⟨(z.re, z.im), ⟨hre, hy.le, by nlinarith [hband.2]⟩, Complex.re_add_im z⟩

theorem smooth_bankFun (h : Bump ψ) (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bankFun ψ n) := by
  unfold bankFun
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => ψ z.re := h.sm.comp Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => bumpIn (Ioo (1 / 2) 1) ((2 : ℝ) ^ n * z.im) :=
    N26_6.bumpIn_spec.1.comp (contDiff_const.mul Complex.imCLM.contDiff)
  exact (h1.mul contDiff_const).mul h2

/-- The bank test is the bank function for large `n`. -/
theorem coe_bankTest (h : Bump ψ) {U : Window} (hU : ∀ x ∈ tsupport ψ, points U ∈ 𝓝[H] (x : ℂ)) :
    ∀ᶠ n in atTop, (bankTest U ψ n : ℂ → ℝ) = bankFun ψ n := by
  filter_upwards [support_bankFun h hU] with n hn
  exact funext (N4_7Inv.asTest_apply_of _ (smooth_bankFun h n) (compact_bankFun h n) hn)

theorem mass_bankTest (h : Bump ψ) {U : Window} (hU : ∀ x ∈ tsupport ψ, points U ∈ 𝓝[H] (x : ℂ)) :
    ∀ᶠ n in atTop, mass (bankTest U ψ n) = 1 := by
  filter_upwards [coe_bankTest h hU] with n hn
  show (∫ z, (bankTest U ψ n : ℂ → ℝ) z) = 1
  rw [hn]; exact integral_bankFun h.one n

/-- The averages of a function with a constant boundary value. -/
theorem bank_average (h : Bump ψ) {f : ℂ → ℝ} (hf : ContinuousOn f H) {c : ℝ}
    (hc : ∀ x ∈ tsupport ψ, Tendsto f (𝓝[H] (x : ℂ)) (𝓝 c)) :
    Tendsto (fun n => ∫ z, f z * bankFun ψ n z) atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hH : ∀ x ∈ tsupport ψ, H ∈ 𝓝[H] (x : ℂ) := fun x _ => self_mem_nhdsWithin
  have hA : ∀ x ∈ tsupport ψ, {z : ℂ | |f z - c| < ε / 2} ∈ 𝓝[H] (x : ℂ) := fun x hx => by
    filter_upwards [Metric.tendsto_nhds.1 (hc x hx) (ε / 2) (half_pos hε)] with z hz
    rwa [Real.dist_eq] at hz
  filter_upwards [support_bankFun h hA, support_bankFun h hH] with n hn hn'
  have hcf : Continuous (bankFun ψ n) := (smooth_bankFun h n).continuous
  have i0 : Integrable (bankFun ψ n) := hcf.integrable_of_hasCompactSupport (compact_bankFun h n)
  have i1 : Integrable fun z => f z * bankFun ψ n z := by
    have h1 : IntegrableOn (fun z => f z * bankFun ψ n z) (tsupport (bankFun ψ n)) :=
      ((hf.mono hn').mul hcf.continuousOn).integrableOn_compact (compact_bankFun h n)
    refine h1.integrable_of_forall_notMem_eq_zero fun z hz => ?_
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have e : (∫ z, f z * bankFun ψ n z) - c = ∫ z, (f z - c) * bankFun ψ n z := by
    have h1 : (fun z => (f z - c) * bankFun ψ n z) = fun z => f z * bankFun ψ n z - c * bankFun ψ n z := by
      funext z; ring
    rw [h1, integral_sub i1 (i0.const_mul c), integral_const_mul, integral_bankFun h.one, mul_one]
  rw [Real.dist_eq, e]
  have h2 : |∫ z, (f z - c) * bankFun ψ n z| ≤ ∫ z, ε / 2 * bankFun ψ n z := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (i0.const_mul _) (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (bankFun_nonneg h n z)]
    by_cases hz : z ∈ tsupport (bankFun ψ n)
    · exact mul_le_mul_of_nonneg_right (le_of_lt (hn hz)) (bankFun_nonneg h n z)
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  rw [integral_const_mul, integral_bankFun h.one, mul_one] at h2
  linarith

open IGBlueprint.Lib.N29_1 in
/-- The Green variance of the bank functions is geometric. -/
theorem bank_variance (h : Bump ψ) : ∃ C ≥ 0, ∀ n,
    greenCov QuantumZipper.H (bankFun ψ n) (bankFun ψ n) ≤ C * (1 / 2 : ℝ) ^ n := by
  let b := bumpIn (Ioo (1 / 2 : ℝ) 1)
  have hb := N26_6.bumpIn_spec
  obtain ⟨M, hM⟩ := (h.cs.isCompact_range h.sm.continuous).isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM _ (mem_range_self _))
  have hMb (x : ℝ) : ψ x ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM _ (mem_range_self x))
  refine ⟨2 * π * M, by positivity, fun n => ?_⟩
  let d := (2 : ℝ) ^ n
  let η := fun y => d * b (d * y)
  have hd : 0 < d := by dsimp [d]; positivity
  have hηc : Continuous η := continuous_const.mul (hb.1.continuous.comp (continuous_const.mul continuous_id))
  have hη0 (y : ℝ) : 0 ≤ η y := mul_nonneg hd.le (hb.2.2.2.1 _)
  have hηint : ∫ y, η y = 1 := by
    dsimp [η]
    rw [integral_const_mul, Measure.integral_comp_mul_left b, hb.2.2.2.2, abs_inv, abs_of_pos hd, smul_eq_mul,
      mul_one, mul_inv_cancel₀ hd.ne']
  have hηsupp (y : ℝ) (hy : η y ≠ 0) : 0 < y ∧ y ≤ d⁻¹ := by
    have hby : b (d * y) ≠ 0 := fun h => hy (by simp [η, h])
    have h := hb.2.2.1 (subset_tsupport _ (show d * y ∈ Function.support b from hby))
    refine ⟨pos_of_mul_pos_right (by linarith [h.1]) hd.le, ?_⟩
    rw [← one_div, le_div_iff₀ hd]
    nlinarith [h.2]
  have he : (fun z : ℂ => ψ z.re * η z.im) = bankFun ψ n := by
    funext z
    dsimp [η, d, bankFun, b]
    ring
  have h1 := (separated_bank_cov_le h.sm.continuous hηc h.nn hη0 h.one hηint hMb (inv_pos.2 hd) hηsupp).2
  rw [he] at h1
  refine h1.trans (le_of_eq ?_)
  show 2 * π * ((2 : ℝ) ^ n)⁻¹ * M = 2 * π * M * (1 / 2) ^ n
  rw [one_div, inv_pow]; ring

end Tests

/-! ### The two base intervals -/

section Nest

variable {N : Nest}

theorem bankOf_bump (hN : N.valid) (i : Side) : Bump (bumpIn (bankOf N i)) ∧
    tsupport (bumpIn (bankOf N i)) ⊆ bankOf N i := by
  cases i
  · exact bump_Ioo hN.2.1.1
  · exact bump_Ioo hN.2.1.2.1

theorem bankOf_sub (hN : N.valid) (i : Side) {x : ℝ} (hx : x ∈ bankOf N i) :
    x ∈ Ioo N.middle.l N.middle.r ∧ x ∈ i.ray := by
  have h1 := hN.2.1.1
  have h2 := hN.2.1.2.1
  cases i
  · have h3 : N.middle.l < x ∧ x < 0 := hx
    exact ⟨⟨h3.1, h3.2.trans h2⟩, by show 0 < (-1 : ℝ) * x; linarith [h3.2]⟩
  · have h3 : 0 < x ∧ x < N.middle.r := hx
    exact ⟨⟨h1.trans h3.1, h3.2⟩, by show 0 < (1 : ℝ) * x; linarith [h3.1]⟩

theorem middle_near (hN : N.valid) (i : Side) : ∀ x ∈ tsupport (bumpIn (bankOf N i)),
    points N.middle.inside ∈ 𝓝[H] (x : ℂ) := fun x hx => by
  have h1 := (bankOf_sub hN i ((bankOf_bump hN i).2 hx)).1
  have hE : realPt x ∉ N.middle.edge.trace := fun h => by
    rcases N4_1Chain.real_edge hN.2.1 h with h2 | h2
    · exact h1.1.ne' h2
    · exact h1.2.ne h2
  obtain ⟨ε, hε, hb, -⟩ := N4_1.nhd_inside hN.2.1 ⟨h1.1.le, h1.2.le⟩ hE
  refine Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨w', hw', e⟩ := hb w hw.1 hw.2
  exact OnePoint.coe_injective e ▸ hw'

/-- **A constant moves the boundary value.** -/
theorem bankVal_shift (hN : N.valid) (i : Side) (η : Fld N.middle.inside) (c v : ℝ) :
    BankVal N i (shift η c) v ↔ BankVal N i η (v - c) := by
  have h1 := mass_bankTest (bankOf_bump hN i).1 (middle_near hN i)
  unfold BankVal
  constructor
  · intro h
    refine (h.sub_const c).congr' ?_
    filter_upwards [h1] with n hn
    rw [N25_2Pin.shift_apply, hn]; ring
  · intro h
    have h2 := h.add_const c
    rw [sub_add_cancel] at h2
    refine h2.congr' ?_
    filter_upwards [h1] with n hn
    rw [N25_2Pin.shift_apply, hn]; ring

theorem measurableSet_bankVal (i : Side) (v : ℝ) : MeasurableSet {η : Fld N.middle.inside | BankVal N i η v} :=
  measurableSet_tendsto _ fun _ => N2_3R.measurable_fld_iff.1 measurable_id _

/-- **The boundary value of the field of a word** on a base interval on which the height is constant. -/
theorem bank_ae (hN : N.valid) {k : ℝ} (w : Word) (i : Side) {c : ℝ}
    (hc : ∀ x ∈ i.ray, x ∉ w.marks ∧ w.heights k x = c) :
    ∀ᵐ g ∂w.field k, BankVal N i (restrictField N.middle.inside g) c := by
  obtain ⟨hb, hbs⟩ := bankOf_bump hN i
  have hV := N25_6Fin.middle_le hN
  have hG := N25_2.gff_gffLaw N37_3.hWin_adm (m := w.mean k)
    ((N2_2Integrand.continuousOn_mean w k).locallyIntegrableOn hWin.isOpen.measurableSet)
  obtain ⟨C, hC, hvar⟩ := bank_variance hb
  let φ : ℕ → HTest := fun n => asTest hWin (bankTest N.middle.inside (bumpIn (bankOf N i)) n)
  have hφ : ∀ᶠ n in atTop, (φ n : ℂ → ℝ) = bankFun (bumpIn (bankOf N i)) n := by
    filter_upwards [coe_bankTest hb (middle_near hN i)] with n hn
    rw [← hn]
    exact N2_3.coe_asTest _ ((bankTest _ _ n).tsupport_subset.trans hV)
  have h1 := N28_3.ae_centered_gff_geometric hG φ C hC (hφ.mono fun n hn => by rw [hn]; exact hvar n)
  have h2 : Tendsto (fun n => ∫ z, w.mean k z * bankFun (bumpIn (bankOf N i)) n z) atTop (𝓝 c) := by
    refine bank_average hb (N2_2Integrand.continuousOn_mean w k) fun x hx => ?_
    obtain ⟨h3, h4⟩ := hc x (bankOf_sub hN i (hbs hx)).2
    rw [← h4]
    exact (N2_2Integrand.mean_ext w k).2.2 x h3
  filter_upwards [h1] with g hg
  have h3 := hg.add h2
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [hφ] with n hn
  rw [N2_3R.restrictField_apply hV]
  show g (φ n) - (∫ z, w.mean k z * φ n z) + _ = g (φ n)
  rw [hn]; ring

end Nest

end IGBlueprint.Lib.N28_2P1
