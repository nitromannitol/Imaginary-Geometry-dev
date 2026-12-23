import IGBlueprint.Lib.N21_2FinKoebe
import IGBlueprint.Lib.N22_1MdualDich

/-!
# Node 22.1: the exterior mean as the real part of a holomorphic function

`extMean_hol` is `N21_2Fin.extMean_ball` on the whole exterior domain, for a single capacity time at
which the exterior map is normalized (no global Loewner hypothesis on the ray). `extMean_far`: near
infinity the exterior mean is bounded and its gradient is at most a constant times `‖z‖⁻²`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical ContDiff

namespace IGBlueprint.Lib.N22_1Mdual

open IGBlueprint IGBlueprint.Lib.N21_2Fin

/-- the exterior domain is open -/
theorem isOpen_ext {e : PlaneRay} {u : ℝ} (hf : reciprocalDisk (e.trace u) u (e.inv u)) :
    IsOpen (e.exterior u) := hf.1.1.2.1.1.preimage OnePoint.continuous_coe

/-- **The exterior mean is the real part of a holomorphic function with a uniform derivative bound.** -/
theorem extMean_hol {e : PlaneRay} {u : ℝ} (hf : reciprocalDisk (e.trace u) u (e.inv u)) (p : Seed) :
    ∃ Φ Φ' : ℂ → ℂ, (∀ w ∈ e.exterior u, HasDerivAt Φ (Φ' w) w) ∧
      (∀ w ∈ e.exterior u, e.extMean p u w = (Φ w).re) ∧
      ∀ w (d : ℝ), 0 < d → ball w (d / 2) ⊆ e.exterior u → ‖Φ' w‖ ≤ lipA p / d := by
  have hO : IsOpen (e.exterior u) := isOpen_ext hf
  have hexp : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos u).ne'
  set jc := e.jCoord u with hjc
  have hJd : DifferentiableOn ℂ jc (e.exterior u) := N21_3.differentiableOn_jCoord hf
  have hJi : InjOn jc (e.exterior u) := fun x hx y hy h => by rw [← N21_3.chart_jCoord hf hx, show e.jCoord u x = e.jCoord u y from h, N21_3.chart_jCoord hf hy]
  have hJm : ∀ w ∈ e.exterior u, ‖jc w‖ < 1 ∧ jc w ≠ 0 := fun w hw =>
    ⟨mem_ball_zero_iff.1 (N21_3.jCoord_mem hf hw).1, (N21_3.jCoord_mem hf hw).2⟩
  have hJ' : ∀ w ∈ e.exterior u, HasDerivAt jc (deriv jc w) w := fun w hw =>
    (hJd.differentiableAt (hO.mem_nhds hw)).hasDerivAt
  have hJ'' : ∀ w ∈ e.exterior u, HasDerivAt (deriv jc) (deriv (deriv jc) w) w := fun w hw =>
    ((hJd.deriv hO).differentiableAt (hO.mem_nhds hw)).hasDerivAt
  have hJ0 : ∀ w ∈ e.exterior u, deriv jc w ≠ 0 := fun w hw =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn hO hJd hJi hw
  have hne : ∀ w ∈ e.exterior u, w ≠ 0 := fun w hw h => zero_notMem_exterior e u (h ▸ hw)
  obtain ⟨hQd, -, hQe⟩ := N21_3.extLog_Q_spec hf
  obtain ⟨hLd, -, hLe⟩ := N21_3.extLog_L_spec hf
  replace hQe : ∀ z ∈ e.exterior u, Complex.exp (e.extLog u (fun x => x * e.jCoord u x / Real.exp u) z) =
    z * jc z / Real.exp u := hQe
  replace hLe : ∀ z ∈ e.exterior u, Complex.exp (e.extLog u (fun x => -x ^ 2 * deriv (e.jCoord u) x / Real.exp u) z) =
    -z ^ 2 * deriv jc z / Real.exp u := hLe
  set Q := e.extLog u (fun x => x * e.jCoord u x / Real.exp u) with hQ
  set L := e.extLog u (fun x => -x ^ 2 * deriv (e.jCoord u) x / Real.exp u) with hL
  have hQ' : ∀ w ∈ e.exterior u, HasDerivAt Q (1 / w + deriv jc w / jc w) w := fun w hw => by
    have h1 : HasDerivAt (fun x => x * jc x / Real.exp u) ((1 * jc w + w * deriv jc w) / Real.exp u) w :=
      ((hasDerivAt_id w).mul (hJ' w hw)).div_const _
    have h2 := log_deriv (hQd.differentiableAt (hO.mem_nhds hw)) (eventually_of_mem (hO.mem_nhds hw) hQe) h1
    convert! h2 using 1
    have := hne w hw; have := (hJm w hw).2
    field_simp
  have hL' : ∀ w ∈ e.exterior u, HasDerivAt L (2 / w + deriv (deriv jc) w / deriv jc w) w := fun w hw => by
    have h0 : HasDerivAt (fun x : ℂ => -x ^ 2) (-(2 * w)) w := by
      have h := (hasDerivAt_pow 2 w).neg
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
      exact h
    have h1 : HasDerivAt (fun x => -x ^ 2 * deriv jc x / Real.exp u)
        ((-(2 * w) * deriv jc w + -w ^ 2 * deriv (deriv jc) w) / Real.exp u) w :=
      (h0.mul (hJ'' w hw)).div_const _
    have h2 := log_deriv (hLd.differentiableAt (hO.mem_nhds hw)) (eventually_of_mem (hO.mem_nhds hw) hLe) h1
    convert! h2 using 1
    have := hne w hw; have := hJ0 w hw
    field_simp
    ring
  let α := -(-e.U u)
  let β := -(-e.V u)
  let c₁ : ℝ := 2 / Real.sqrt p.q
  let c₂ : ℝ := p.ρ / Real.sqrt p.q
  let c₀ : ℝ := p.C - (-e.U u + p.ρ * (-e.V u) / 2) / Real.sqrt p.q + p.b * u - π * p.σ
  refine ⟨fun w => c₀ + c₁ * Complex.I * Complex.log (1 - jc w * cis α) + c₂ * Complex.I * Complex.log (1 - jc w * cis β)
      - p.a * Complex.I * Q w + p.σ * Complex.I * L w + p.b * Q w,
    fun w => c₁ * Complex.I * (-(deriv jc w * cis α) / (1 - jc w * cis α)) + c₂ * Complex.I * (-(deriv jc w * cis β) / (1 - jc w * cis β))
      - p.a * Complex.I * (1 / w + deriv jc w / jc w) + p.σ * Complex.I * (2 / w + deriv (deriv jc) w / deriv jc w)
      + p.b * (1 / w + deriv jc w / jc w), fun w hw => ?_, fun w hw => ?_, fun w d hd hBw => ?_⟩
  · have h1 := hw
    exact (((((arg_deriv (hJ' w h1) (hJm w h1).1 α).const_mul (c₁ * Complex.I)).const_add (c₀ : ℂ)).add
      ((arg_deriv (hJ' w h1) (hJm w h1).1 β).const_mul (c₂ * Complex.I))).sub ((hQ' w h1).const_mul (p.a * Complex.I))).add
      ((hL' w h1).const_mul (p.σ * Complex.I)) |>.add ((hQ' w h1).const_mul (p.b : ℂ))
  · show (CircleWord.reciprocal (-e.U u) (-e.V u) p.ρ).harmonic p.q p.C (jc w) +
      (p.a * (Q w).im - p.σ * (L w).im + p.b * (Q w).re + p.b * u - π * p.σ) = _
    rw [harmonic_recip, ← Complex.log_im, ← Complex.log_im]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, α, β, c₀, c₁, c₂]
    ring
  · have hd2 : 0 < d / 2 := by linarith
    have h1 : w ∈ e.exterior u := hBw (mem_ball_self hd2)
    have hwn : d / 2 ≤ ‖w‖ := by
      by_contra h
      push Not at h
      exact zero_notMem_exterior e u (hBw (by rwa [mem_ball, dist_comm, dist_zero_right]))
    have hwp : 0 < ‖w‖ := hd2.trans_le hwn
    have b1 : ∀ x : ℝ, ‖-(deriv jc w * cis x) / (1 - jc w * cis x)‖ ≤ 8 / d := fun x => by
      refine (arg_bound hd2 (hJd.mono hBw) (hJi.mono hBw) (fun y hy => (hJm y (hBw hy)).1) x).trans (le_of_eq ?_)
      field_simp; ring
    have b2 : ‖deriv jc w / jc w‖ ≤ 8 / d := by
      have h2 := omit_bound hd2 (hJd.mono hBw) (hJi.mono hBw) (v := 0) (by
        rintro ⟨y, hy, h⟩; exact (hJm y (hBw hy)).2 h)
      rw [sub_zero] at h2
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hJm w h1).2)]
      refine h2.trans (le_of_eq ?_)
      field_simp; ring
    have b3 : ‖deriv (deriv jc) w / deriv jc w‖ ≤ 8 / d := by
      have h2 := second_bound hd2 (hJd.mono hBw) (hJi.mono hBw)
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hJ0 w h1))]
      refine h2.trans (le_of_eq ?_)
      field_simp; ring
    have b4 : ‖1 / w‖ ≤ 2 / d := by
      rw [norm_div, norm_one, div_le_div_iff₀ hwp hd]; linarith
    have b5 : ‖2 / w‖ ≤ 4 / d := by
      rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_div_iff₀ hwp hd]; linarith
    have b6 : ‖1 / w + deriv jc w / jc w‖ ≤ 10 / d :=
      (norm_add_le _ _).trans ((add_le_add b4 b2).trans (le_of_eq (by ring)))
    have b7 : ‖2 / w + deriv (deriv jc) w / deriv jc w‖ ≤ 12 / d :=
      (norm_add_le _ _).trans ((add_le_add b5 b3).trans (le_of_eq (by ring)))
    have nI : ∀ (x : ℝ) (y : ℂ), ‖(x : ℂ) * Complex.I * y‖ = |x| * ‖y‖ := fun x y => by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have nR : ∀ (x : ℝ) (y : ℂ), ‖(x : ℂ) * y‖ = |x| * ‖y‖ := fun x y => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
    rw [nI, nI, nI, nI, nR]
    have hc₁ : |c₁| = 2 / Real.sqrt p.q := abs_of_nonneg (by positivity)
    have t1 := mul_le_mul_of_nonneg_left (b1 α) (abs_nonneg c₁)
    have t2 := mul_le_mul_of_nonneg_left (b1 β) (abs_nonneg c₂)
    have t3 := mul_le_mul_of_nonneg_left b6 (abs_nonneg p.a)
    have t4 := mul_le_mul_of_nonneg_left b7 (abs_nonneg p.σ)
    have t5 := mul_le_mul_of_nonneg_left b6 (abs_nonneg p.b)
    refine (add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5).trans (le_of_eq ?_)
    rw [hc₁]
    show _ = ((2 / Real.sqrt p.q) * 8 + |c₂| * 8 + (|p.a| + |p.b|) * 10 + |p.σ| * 12) / d
    ring

/-- the norm of the gradient of a real part -/
theorem norm_fderiv_re_le {f : ℂ → ℝ} {Φ : ℂ → ℂ} {c z : ℂ} (h : HasDerivAt Φ c z)
    (hf : f =ᶠ[𝓝 z] fun w => (Φ w).re) : ‖fderiv ℝ f z‖ ≤ ‖c‖ := by
  have h1 : HasFDerivAt (fun w => (Φ w).re)
      (Complex.reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ)) z :=
    Complex.reCLM.hasFDerivAt.comp z (h.hasFDerivAt.restrictScalars ℝ)
  rw [hf.fderiv_eq, h1.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  show ‖x • c‖ = ‖c‖ * ‖x‖
  rw [smul_eq_mul, norm_mul, mul_comm]

/-- the exterior domain is a neighbourhood of infinity -/
theorem ext_far {e : PlaneRay} {u : ℝ} (hf : reciprocalDisk (e.trace u) u (e.inv u)) :
    ∀ᶠ z in cocompact ℂ, z ∈ e.exterior u := by
  have h1 : IsOpen (unboundedComp (e.trace u)) := hf.1.1.2.1.1
  have h2 : pole ∈ unboundedComp (e.trace u) := mem_connectedComponentIn (by
    rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz)
  have h3 : Tendsto (fun z : ℂ => pt z) (cocompact ℂ) (𝓝 pole) := by
    rw [← coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  exact h3 (h1.mem_nhds h2)

/-- **The exterior mean near infinity.** -/
theorem extMean_far {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → z ∈ e.exterior s ∧ |e.extMean p s z| ≤ C ∧
      ‖fderiv ℝ (e.extMean p s) z‖ ≤ C / ‖z‖ ^ 2 := by
  have hO := isOpen_ext hf
  have hJd := N21_3.differentiableOn_jCoord hf
  have hJi : InjOn (e.jCoord s) (e.exterior s) := fun x hx y hy h => by
    rw [← N21_3.chart_jCoord hf hx, h, N21_3.chart_jCoord hf hy]
  have hH := N21_3.differentiableOn_firstH hf p
  -- the outer function near zero
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hH.continuousOn.mono hsub)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    ((hH.deriv isOpen_ball).continuousOn.mono hsub)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 (by simp))
  obtain ⟨-, hQt, hQe⟩ := N21_3.extLog_Q_spec hf
  have ev1 : ∀ᶠ z in cocompact ℂ, ‖e.jCoord s z‖ < 1 / 2 := by
    have := (N21_3.tendsto_jCoord hf).norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have ev2 : ∀ᶠ z in cocompact ℂ, ‖z * e.jCoord s z / Real.exp s‖ < 2 := by
    have h1 := ((Complex.continuous_exp.tendsto 0).comp hQt).norm
    rw [Complex.exp_zero, norm_one] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)), ext_far hf] with z hz hze
    rw [← hQe z hze]; exact hz
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ z : ℂ, R₀ ≤ ‖z‖ →
      ‖e.jCoord s z‖ < 1 / 2 ∧ ‖z * e.jCoord s z / Real.exp s‖ < 2 ∧ z ∈ e.exterior s := by
    have h1 := ev1.and (ev2.and (ext_far hf))
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap] at h1
    obtain ⟨R₀, h⟩ := eventually_atTop.1 h1
    exact ⟨R₀, fun z hz => h _ hz z rfl⟩
  have hE := Real.exp_pos s
  set R := 2 * max R₀ 1 with hR
  have hR1 : 1 ≤ max R₀ 1 := le_max_right _ _
  refine ⟨max |M₁| (M₂ * (16 * Real.exp s)), R, (abs_nonneg _).trans (le_max_left _ _), by linarith,
    fun z hz => ?_⟩
  have hzR : max R₀ 1 ≤ ‖z‖ / 2 := by rw [hR] at hz; linarith
  have hz0 : 0 < ‖z‖ := by linarith
  have hfar : ∀ w ∈ ball z (‖z‖ / 2), R₀ ≤ ‖w‖ := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have := norm_sub_norm_le z w
    rw [norm_sub_rev] at this
    linarith [le_max_left R₀ 1]
  have hB : ball z (‖z‖ / 2) ⊆ e.exterior s := fun w hw => (hR₀ w (hfar w hw)).2.2
  have hzB : z ∈ ball z (‖z‖ / 2) := mem_ball_self (half_pos hz0)
  obtain ⟨j1, j2, hze⟩ := hR₀ z (hfar z hzB)
  have hjm : e.jCoord s z ∈ closedBall (0 : ℂ) (1 / 2) := mem_closedBall_zero_iff.2 j1.le
  -- the outer form
  have hform : ∀ w ∈ e.exterior s, e.extMean p s w = (N21_3.firstH e p s (e.jCoord s w)).re :=
    fun w hw => by
      rw [N21_3.re_firstH, N21_3.meanDisc_eq hf p (N21_3.jCoord_mem hf hw), N21_3.chart_jCoord hf hw]
  have hj3 : ‖z‖ * ‖e.jCoord s z‖ ≤ 2 * Real.exp s := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hE.le, div_lt_iff₀ hE] at j2
    exact j2.le
  have hj4 : ‖deriv (e.jCoord s) z‖ ≤ 16 * Real.exp s / ‖z‖ ^ 2 := by
    have h2 := omit_bound (half_pos hz0) (hJd.mono hB) (hJi.mono hB) (v := 0) (by
      rintro ⟨y, hy, h⟩; exact (N21_3.jCoord_mem hf (hB hy)).2 h)
    rw [sub_zero] at h2
    refine h2.trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc 4 / (‖z‖ / 2) * ‖e.jCoord s z‖ * ‖z‖ ^ 2 = 8 * (‖z‖ * ‖e.jCoord s z‖) := by
          field_simp; ring
      _ ≤ 16 * Real.exp s := by linarith
  refine ⟨hze, ?_, ?_⟩
  · rw [hform z hze]
    exact ((Complex.abs_re_le_norm _).trans ((hM₁ _ hjm).trans (le_abs_self _))).trans (le_max_left _ _)
  · have hd1 : HasDerivAt (e.jCoord s) (deriv (e.jCoord s) z) z :=
      (hJd.differentiableAt (hO.mem_nhds hze)).hasDerivAt
    have hd2 : HasDerivAt (N21_3.firstH e p s) (deriv (N21_3.firstH e p s) (e.jCoord s z))
        (e.jCoord s z) := (hH.differentiableAt (isOpen_ball.mem_nhds (hsub hjm))).hasDerivAt
    refine (norm_fderiv_re_le (hd2.comp z hd1) (eventually_of_mem (hO.mem_nhds hze) hform)).trans ?_
    rw [norm_mul]
    refine (mul_le_mul (hM₂ _ hjm) hj4 (norm_nonneg _) hM₂0).trans ?_
    rw [← mul_div_assoc]
    gcongr
    exact le_max_right _ _

/-- The exterior mean is smooth. -/
theorem extMean_smooth {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) :
    ContDiffOn ℝ ∞ (e.extMean p s) (e.exterior s) := by
  obtain ⟨Φ, Φ', h1, h2, -⟩ := extMean_hol hf p
  exact (contDiffOn_re (isOpen_ext hf) fun w hw =>
    (h1 w hw).differentiableAt.differentiableWithinAt).congr h2

end IGBlueprint.Lib.N22_1Mdual
