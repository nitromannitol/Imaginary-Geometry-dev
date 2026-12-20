import IGBlueprint.Lib.N62_4ChartLawCompose

/-!
# Q007 §1: square-summable shifts and local absolute continuity

Advisor answer 007 §1: "On the indicated event `B = ℓ(R_X)` satisfies
`B'' = ℓ''(R_X)(R_X')² + ℓ'(R_X) R_X' A_X'`. The multipliers are bounded for this draw. The
circular mean squares of `A_X'` are uniformly bounded over radii below one, by Parseval. The
same holds for `B''`, so Parseval and increasing radii give `∑_n b_n² < ∞`." "Taking the union
proves the claim."

* `Good X`: absolutely and square summable code whose map stays in a disk of radius `rad q < 1`;
  `measurableSet_good`, `Good.mapsTo`, `good_of_bound`.
* `summable_sq_chartShift`: on `Good`, `∑_n b_n(X_{<n})² < ∞`.
* `absGood_composeCode`, `chart_compose`: the composed code converges absolutely, and
  `A_Y = A_X + ℓ ∘ R_X` and `R_Y = L ∘ R_X` on the disk.
* **`compose_null`**: `gauss S = 0 → gauss ({Good} ∩ composeCode ℓ ⁻¹' S) = 0`, and
  **`compose_ac`**: `(gauss.restrict {Good}).map (composeCode ℓ) ≪ gauss`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped Nat
namespace IGBlueprint.Lib.N62_4ChartLaw

/-! ### The good event -/

/-- The radii `1 - 1/(q+2)`. -/
def rad (q : ℕ) : ℝ := 1 - 1 / ((q : ℝ) + 2)

theorem rad_lt_one (q : ℕ) : rad q < 1 := by
  have : 0 < 1 / ((q : ℝ) + 2) := by positivity
  unfold rad
  linarith

theorem rad_nonneg (q : ℕ) : 0 ≤ rad q := by
  have : 1 / ((q : ℝ) + 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  unfold rad
  linarith

theorem exists_rad {ρ : ℝ} (hρ : ρ < 1) : ∃ q : ℕ, ρ ≤ rad q := by
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / (1 - ρ))
  refine ⟨q, ?_⟩
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 1 / ((q : ℝ) + 2) ≤ 1 - ρ := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ h1] at hq
    nlinarith
  unfold rad
  linarith

/-- The good event: absolutely and square summable codes whose map stays in a smaller disk. -/
def Good (X : ℕ → ℝ) : Prop :=
  AbsGood X ∧ SqGood X ∧ ∃ q : ℕ, ∀ z ∈ ball (0 : ℂ) 1, ‖primCode X z‖ ≤ rad q

theorem good_of_bound {X : ℕ → ℝ} (h1 : AbsGood X) (h2 : SqGood X) {ρ : ℝ} (hρ : ρ < 1)
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖primCode X z‖ ≤ ρ) : Good X := by
  obtain ⟨q, hq⟩ := exists_rad hρ
  exact ⟨h1, h2, q, fun z hz => (h z hz).trans hq⟩

theorem Good.mapsTo {X : ℕ → ℝ} (hX : Good X) : MapsTo (primCode X) (ball 0 1) (ball 0 1) := by
  obtain ⟨-, -, q, hq⟩ := hX
  intro z hz
  rw [mem_ball_zero_iff]
  exact (hq z hz).trans_lt (rad_lt_one q)

theorem measurableSet_good : MeasurableSet {X : ℕ → ℝ | Good X} := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense (ball (0 : ℂ) 1)
  have hE : {X : ℕ → ℝ | Good X} = {X | AbsGood X} ∩ {X | SqGood X} ∩
      ⋃ q : ℕ, ⋂ w ∈ s, {X | ‖primCode X (w : ℂ)‖ ≤ rad q} := by
    ext X
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, Good]
    constructor
    · rintro ⟨h1, h2, q, hq⟩
      exact ⟨⟨h1, h2⟩, q, fun w _ => hq w w.2⟩
    · rintro ⟨⟨h1, h2⟩, q, hq⟩
      refine ⟨h1, h2, q, fun z hz => ?_⟩
      have hc : Continuous (fun w : ball (0 : ℂ) 1 => ‖primCode X w‖) :=
        ((differentiableOn_primCode h1).continuousOn.domRestrict).norm
      have hcl : IsClosed {w : ball (0 : ℂ) 1 | ‖primCode X w‖ ≤ rad q} :=
        isClosed_le hc continuous_const
      have hsub : s ⊆ {w : ball (0 : ℂ) 1 | ‖primCode X w‖ ≤ rad q} := fun w hw => hq w hw
      have hcs := hcl.closure_subset_iff.2 hsub
      rw [hsd.closure_eq] at hcs
      exact hcs (mem_univ ⟨z, hz⟩)
  rw [hE]
  refine (measurableSet_absGood.inter measurableSet_sqGood).inter (MeasurableSet.iUnion fun q => ?_)
  refine MeasurableSet.biInter hsc fun w _ => measurableSet_le ?_ measurable_const
  have hm := measurable_primCode.comp (measurable_id.prodMk (measurable_const (a := (w : ℂ))))
  exact hm.norm

/-! ### Derivatives of `ℓ ∘ R_X` -/

theorem deriv_deriv_chart {ℓ : ℂ → ℂ} (hℓ : DifferentiableOn ℂ ℓ (ball 0 1)) {X : ℕ → ℝ}
    (hX : AbsGood X) (hR : MapsTo (primCode X) (ball 0 1) (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (deriv (ℓ ∘ primCode X)) z =
      deriv (deriv ℓ) (primCode X z) * Complex.exp (logCode X z) * Complex.exp (logCode X z) +
        deriv ℓ (primCode X z) * (Complex.exp (logCode X z) * deriv (logCode X) z) := by
  have hev : deriv (ℓ ∘ primCode X) =ᶠ[𝓝 z]
      fun w => deriv ℓ (primCode X w) * Complex.exp (logCode X w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (((hℓ _ (hR hw)).differentiableAt (isOpen_ball.mem_nhds (hR hw))).hasDerivAt.comp w
      (hasDerivAt_primCode hX hw)).deriv
  rw [hev.deriv_eq]
  have hd1 : HasDerivAt (fun w => deriv ℓ (primCode X w))
      (deriv (deriv ℓ) (primCode X z) * Complex.exp (logCode X z)) z :=
    (((hℓ.deriv isOpen_ball) _ (hR hz)).differentiableAt
      (isOpen_ball.mem_nhds (hR hz))).hasDerivAt.comp z (hasDerivAt_primCode hX hz)
  have hd2 : HasDerivAt (fun w => Complex.exp (logCode X w))
      (Complex.exp (logCode X z) * deriv (logCode X) z) z :=
    (((differentiableOn_logCode hX) z hz).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp
  exact (hd1.mul hd2).deriv

theorem tcoef_deriv_logCode {X : ℕ → ℝ} (hX : AbsGood X) (m : ℕ) :
    tcoef (deriv (logCode X)) m = ((m : ℂ) + 1) * coef X (m + 1) := by
  have hne : ((m ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  rw [tcoef, ← iteratedDeriv_succ', iteratedDeriv_logCode hX, aJet, Nat.factorial_succ]
  push_cast
  field_simp

theorem norm_sq_tcoef_deriv_logCode_le {X : ℕ → ℝ} (hX : AbsGood X) (m : ℕ) :
    ‖tcoef (deriv (logCode X)) m‖ ^ 2 ≤ X (m + 1) ^ 2 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
  rw [tcoef_deriv_logCode hX, norm_mul, norm_coef]
  have h1 : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
    rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast
    ring
  rw [h1]
  push_cast
  set v : ℝ := (m : ℝ) + 1 with hv
  set u : ℝ := (m : ℝ) + 1 + 1 with hu
  have hv0 : 0 < v := by positivity
  have hvu : v ≤ u := by rw [hv, hu]; linarith
  have hu0 : 0 < u := by linarith
  have hvu2 : v ^ 2 / u ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ hv0.le hvu 2
  calc (v * (|X (m + 1)| / u ^ 2)) ^ 2 = X (m + 1) ^ 2 / u ^ 2 * (v ^ 2 / u ^ 2) := by
        rw [mul_pow, div_pow, sq_abs]
        field_simp
    _ ≤ X (m + 1) ^ 2 / u ^ 2 * 1 := mul_le_mul_of_nonneg_left hvu2 (by positivity)
    _ = X (m + 1) ^ 2 / u ^ 2 := mul_one _

theorem norm_add_natCast_two (m : ℕ) : ‖(m : ℂ) + 2‖ = (m : ℝ) + 2 := by
  rw [show (m : ℂ) + 2 = ((m + 2 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
  push_cast
  ring

theorem norm_add_natCast_one (m : ℕ) : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
  rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
  push_cast
  ring

/-! ### Square summability -/

/-- **On the good event the shifts are square summable.** -/
theorem summable_sq_chartShift {ℓ : ℂ → ℂ} (hℓ : DifferentiableOn ℂ ℓ (ball 0 1)) {X : ℕ → ℝ}
    (hX : Good X) : Summable fun n => chartShift ℓ n (pre n X) ^ 2 := by
  have hR : MapsTo (primCode X) (ball 0 1) (ball 0 1) := hX.mapsTo
  obtain ⟨habs, hsq, q, hq⟩ := hX
  set g := ℓ ∘ primCode X with hgdef
  set A' := deriv (logCode X) with hA'def
  set h := deriv (deriv g) with hhdef
  have hg : DifferentiableOn ℂ g (ball 0 1) := hℓ.comp (differentiableOn_primCode habs) hR
  have hh : DifferentiableOn ℂ h (ball 0 1) := (hg.deriv isOpen_ball).deriv isOpen_ball
  have hA' : DifferentiableOn ℂ A' (ball 0 1) := (differentiableOn_logCode habs).deriv isOpen_ball
  have hK : closedBall (0 : ℂ) (rad q) ⊆ ball 0 1 := closedBall_subset_ball (rad_lt_one q)
  have h0K : (0 : ℂ) ∈ closedBall (0 : ℂ) (rad q) := mem_closedBall_self (rad_nonneg q)
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) (rad q)).exists_bound_of_continuousOn
    ((hℓ.deriv isOpen_ball).continuousOn.mono hK)
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : ℂ) (rad q)).exists_bound_of_continuousOn
    (((hℓ.deriv isOpen_ball).deriv isOpen_ball).continuousOn.mono hK)
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 h0K)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0 h0K)
  set E := Real.exp (∑' n, |X n| / ((n : ℝ) + 1) ^ 2) with hEdef
  have hE : ∀ z ∈ ball (0 : ℂ) 1, ‖Complex.exp (logCode X z)‖ ≤ E := fun z hz =>
    (Complex.norm_exp_le_exp_norm _).trans
      (Real.exp_le_exp.2 (norm_logCode_le habs (mem_ball_zero_iff.1 hz).le))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set a := 2 * (C₂ * E ^ 2) ^ 2 with ha
  set b := 2 * (C₁ * E) ^ 2 with hb
  have hb0 : 0 ≤ b := by positivity
  -- the pointwise bound on `B''`
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ^ 2 ≤ a + b * ‖A' z‖ ^ 2 := by
    intro z hz
    have hRz : primCode X z ∈ closedBall (0 : ℂ) (rad q) := mem_closedBall_zero_iff.2 (hq z hz)
    have e1 := hE z hz
    have c1 := hC₁ _ hRz
    have c2 := hC₂ _ hRz
    have hA0 := norm_nonneg (A' z)
    have hnorm : ‖h z‖ ≤ C₂ * E ^ 2 + C₁ * E * ‖A' z‖ := by
      rw [hhdef, hgdef, deriv_deriv_chart hℓ habs hR hz]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      have t1 : ‖deriv (deriv ℓ) (primCode X z)‖ * ‖Complex.exp (logCode X z)‖ *
          ‖Complex.exp (logCode X z)‖ ≤ C₂ * E * E :=
        mul_le_mul (mul_le_mul c2 e1 (norm_nonneg _) hC₂0) e1 (norm_nonneg _)
          (mul_nonneg hC₂0 hE0)
      have t2 : ‖deriv ℓ (primCode X z)‖ * (‖Complex.exp (logCode X z)‖ * ‖deriv (logCode X) z‖)
          ≤ C₁ * (E * ‖A' z‖) :=
        mul_le_mul c1 (mul_le_mul_of_nonneg_right e1 hA0) (by positivity) hC₁0
      calc _ ≤ C₂ * E * E + C₁ * (E * ‖A' z‖) := add_le_add t1 t2
        _ = C₂ * E ^ 2 + C₁ * E * ‖A' z‖ := by ring
    have hsq2 : ‖h z‖ ^ 2 ≤ (C₂ * E ^ 2 + C₁ * E * ‖A' z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hab : (C₂ * E ^ 2 + C₁ * E * ‖A' z‖) ^ 2 ≤ a + b * ‖A' z‖ ^ 2 := by
      rw [ha, hb]
      nlinarith [sq_nonneg (C₂ * E ^ 2 - C₁ * E * ‖A' z‖)]
    exact hsq2.trans hab
  -- square summability of the coefficients of `A_X'`
  have hT : Summable fun m => ‖tcoef A' m‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun m => sq_nonneg _)
      (fun m => norm_sq_tcoef_deriv_logCode_le habs m) ?_
    exact hsq.comp_injective (add_left_injective 1)
  set T := ∑' m, ‖tcoef A' m‖ ^ 2 with hTdef
  -- circle averages of `‖B''‖²` are bounded below radius one
  have havg : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Real.circleAverage (fun z => ‖h z‖ ^ 2) 0 r ≤ a + b * T := by
    intro r hr0 hr1
    have hsph : sphere (0 : ℂ) |r| ⊆ ball 0 1 := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      rw [mem_ball_zero_iff, hz, abs_of_nonneg hr0]
      exact hr1
    have hcA : ContinuousOn (fun z => ‖A' z‖ ^ 2) (ball 0 1) := hA'.continuousOn.norm.pow 2
    have hi1 : CircleIntegrable (fun z => ‖h z‖ ^ 2) 0 r :=
      ((hh.continuousOn.norm.pow 2).mono hsph).circleIntegrable'
    have hib : CircleIntegrable (fun z => b * ‖A' z‖ ^ 2) 0 r :=
      ((continuousOn_const.mul hcA).mono hsph).circleIntegrable'
    have hi2 : CircleIntegrable (fun z => a + b * ‖A' z‖ ^ 2) 0 r :=
      ((continuousOn_const.add (continuousOn_const.mul hcA)).mono hsph).circleIntegrable'
    have hmono := Real.circleAverage_mono hi1 hi2 (fun z hz => hpt z (hsph hz))
    have hlin : Real.circleAverage (fun z => a + b * ‖A' z‖ ^ 2) 0 r =
        a + b * Real.circleAverage (fun z => ‖A' z‖ ^ 2) 0 r := by
      rw [Real.circleAverage_fun_add (circleIntegrable_const a 0 r) hib, Real.circleAverage_const]
      have hs := Real.circleAverage_fun_smul (a := b) (f := fun z => ‖A' z‖ ^ 2) (c := 0) (R := r)
      simp only [smul_eq_mul] at hs
      rw [hs]
    have hle1 : ∀ m, ‖tcoef A' m‖ ^ 2 * r ^ (2 * m) ≤ ‖tcoef A' m‖ ^ 2 := fun m =>
      mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0 hr1.le)
    have hle : Real.circleAverage (fun z => ‖A' z‖ ^ 2) 0 r ≤ T :=
      hasSum_le hle1 (hasSum_sq_tcoef hA' hr0 hr1) hT.hasSum
    rw [hlin] at hmono
    calc _ ≤ _ := hmono
      _ ≤ a + b * T := by
        have := mul_le_mul_of_nonneg_left hle hb0
        linarith
  obtain ⟨hsumh, -⟩ := summable_sq_tcoef_of_le hh havg
  -- `B''` and `B` coefficients
  have hrel : ∀ m, tcoef g (m + 2) * (((m : ℂ) + 2) * ((m : ℂ) + 1)) = tcoef h m := by
    intro m
    have hne : ((m ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    have hd : iteratedDeriv (m + 2) g 0 = iteratedDeriv m h 0 := by
      rw [show m + 2 = m + 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_succ']
    rw [tcoef, tcoef, hd, show m + 2 = m + 1 + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hm11 : (m : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hm11 (mul_ne_zero hm1 hne)) hne]
    ring
  have hbd : ∀ m, chartShift ℓ (m + 2) (pre (m + 2) X) ^ 2 ≤ 25 * ‖tcoef h m‖ ^ 2 := by
    intro m
    rw [chartShift_pre, chartCoef_eq_tcoef hℓ habs hR]
    set w := tcoef g (m + 2) with hwdef
    have hw : ‖tcoef h m‖ = ‖w‖ * (((m : ℝ) + 2) * ((m : ℝ) + 1)) := by
      rw [← hrel m, norm_mul, norm_mul, norm_add_natCast_two, norm_add_natCast_one]
    have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have h1 : w.re ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hre 2
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h2 : ((m : ℝ) + 2 + 1) ^ 2 ≤ 5 * (((m : ℝ) + 2) * ((m : ℝ) + 1)) := by nlinarith
    rw [hw]
    push_cast
    calc (((m : ℝ) + 2 + 1) ^ 2 * w.re) ^ 2 = (((m : ℝ) + 2 + 1) ^ 2) ^ 2 * w.re ^ 2 := by ring
      _ ≤ (5 * (((m : ℝ) + 2) * ((m : ℝ) + 1))) ^ 2 * ‖w‖ ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h2 2) h1 (sq_nonneg _) (by positivity)
      _ = 25 * (‖w‖ * (((m : ℝ) + 2) * ((m : ℝ) + 1))) ^ 2 := by ring
  refine (summable_nat_add_iff 2).1 ?_
  exact Summable.of_nonneg_of_le (fun m => sq_nonneg _) hbd (hsumh.mul_left 25)

theorem exists_sumSq_le {ℓ : ℂ → ℂ} (hℓ : DifferentiableOn ℂ ℓ (ball 0 1)) {X : ℕ → ℝ}
    (hX : Good X) : ∃ M : ℕ, ∀ n, sumSq (chartShift ℓ) n (pre n X) ≤ M := by
  have hs := summable_sq_chartShift hℓ hX
  obtain ⟨M, hM⟩ := exists_nat_ge (∑' n, chartShift ℓ n (pre n X) ^ 2)
  refine ⟨M, fun n => ?_⟩
  rw [sumSq_pre]
  exact (hs.sum_le_tsum _ (fun m _ => sq_nonneg _)).trans hM

/-- The composed code converges absolutely. -/
theorem absGood_composeCode {ℓ : ℂ → ℂ} (hℓ : DifferentiableOn ℂ ℓ (ball 0 1)) {X : ℕ → ℝ}
    (hX : Good X) : AbsGood (composeCode ℓ X) := by
  have hs := summable_sq_chartShift hℓ hX
  have hu : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa only [Nat.cast_add, Nat.cast_one] using this
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ((hX.1.add hs).add hu)
  show |X n + chartShift ℓ n (pre n X)| / ((n : ℝ) + 1) ^ 2 ≤ _
  set c := chartShift ℓ n (pre n X)
  set u := ((n : ℝ) + 1) ^ 2 with hudef
  have hu1 : 1 ≤ u := by
    rw [hudef]
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hu0 : 0 < u := by linarith
  have h1 : |X n + c| / u ≤ |X n| / u + |c| / u := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) hu0.le
  have h2 : |c| / u ≤ c ^ 2 + 1 / u := by
    by_cases hc : |c| ≤ 1
    · have : |c| / u ≤ 1 / u := div_le_div_of_nonneg_right hc hu0.le
      nlinarith [sq_nonneg c]
    · replace hc : 1 < |c| := not_le.1 hc
      have h3 : |c| / u ≤ |c| := div_le_self (abs_nonneg _) hu1
      have h4 : |c| ≤ c ^ 2 := by
        rw [← sq_abs]
        nlinarith
      have : 0 ≤ 1 / u := by positivity
      linarith
  linarith

/-- **The composed chart**: absolute convergence and the two code identities on the disk. -/
theorem chart_compose {L ℓ : ℂ → ℂ} (hℓ : DifferentiableOn ℂ ℓ (ball 0 1))
    (hℓr : ∀ k, starRingEnd ℂ (iteratedDeriv k ℓ 0) = iteratedDeriv k ℓ 0)
    (hL : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt L (Complex.exp (ℓ z)) z) (hL0 : L 0 = 0)
    {X : ℕ → ℝ} (hX : Good X) :
    AbsGood (composeCode ℓ X) ∧
      (∀ z ∈ ball (0 : ℂ) 1, logCode (composeCode ℓ X) z = logCode X z + ℓ (primCode X z)) ∧
      ∀ z ∈ ball (0 : ℂ) 1, primCode (composeCode ℓ X) z = L (primCode X z) := by
  have hY := absGood_composeCode hℓ hX
  exact ⟨hY, fun z hz => logCode_composeCode hℓ hℓr hX.1 hX.mapsTo hz,
    fun z hz => primCode_composeCode hℓ hℓr hL hL0 hX.1 hX.mapsTo hY hz⟩

/-! ### Local absolute continuity -/

/-- **Local absolute continuity, null-set form.** -/
theorem compose_null {ℓ : ℂ → ℂ} (hℓ : DifferentiableOn ℂ ℓ (ball 0 1)) {S : Set (ℕ → ℝ)}
    (hS : gauss S = 0) : gauss ({X | Good X} ∩ composeCode ℓ ⁻¹' S) = 0 := by
  refine measure_mono_null ?_ (shift_null (chartShift ℓ) (measurable_chartShift ℓ) hS)
  intro X hX
  exact ⟨exists_sumSq_le hℓ hX.1, hX.2⟩

/-- **Local absolute continuity**: the law of the composed code restricted to the good event is
absolutely continuous with respect to the product Gaussian law. -/
theorem compose_ac {ℓ : ℂ → ℂ} (hℓ : DifferentiableOn ℂ ℓ (ball 0 1)) :
    (gauss.restrict {X | Good X}).map (composeCode ℓ) ≪ gauss := by
  refine Measure.AbsolutelyContinuous.mk fun S hSm hS => ?_
  rw [Measure.map_apply (measurable_composeCode ℓ) hSm,
    Measure.restrict_apply (measurable_composeCode ℓ hSm), inter_comm]
  exact compose_null hℓ hS

end IGBlueprint.Lib.N62_4ChartLaw
