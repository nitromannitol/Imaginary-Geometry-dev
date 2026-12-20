import IGBlueprint.Lib.N26_6
import IGBlueprint.Lib.N4_7Inv
import IGBlueprint.Lib.N25_2Pin

/-!
# Bank tests of an opening have eventually unit mass

For a valid opening `o`, the anchoring interval `o.interval` is a genuine open interval around
`o.x` whose closure stays in `3R/2 < |y| < 2R`. Its bump `bumpIn o.interval` has unit integral,
and for all large `n` the bank test `bankTest (hCap (2R)) (bumpIn o.interval) n` is the test
`z ↦ ψ(Re z) · 2ⁿ · b(2ⁿ Im z)` of mass one.

Consequence (`reads_shift`): a reading cannot hold both for a field and for its shift by a
nonzero constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.BankTest

open IGBlueprint

/-! ### The anchoring interval -/

theorem isClosed_marks (w : Word) : IsClosed w.marks := by
  unfold Word.marks InteractingSLE.forceJumpSet
  exact (((finite_range _).union (finite_range _)).insert 0).isClosed

/-- The defining property of the half width of the anchoring interval. -/
def HalfWidth (o : Opening) (d : ℝ) : Prop :=
  0 < d ∧ ∀ y ∈ Icc (o.x - d) (o.x + d), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R) ∧ y ∉ o.word.marks

theorem exists_halfWidth {o : Opening} (hv : o.valid) : ∃ d, HalfWidth o d := by
  set S := {y : ℝ | |y| ∈ Ioo (3 * o.R / 2) (2 * o.R)} ∩ o.word.marksᶜ
  have hS : IsOpen S :=
    (isOpen_Ioo.preimage continuous_abs).inter (isClosed_marks _).isOpen_compl
  have hx : o.x ∈ S := ⟨hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS o.x hx
  refine ⟨ε / 2, by positivity, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

theorem halfWidth_spec {o : Opening} (hv : o.valid) :
    HalfWidth o (Classical.epsilon fun d : ℝ => 0 < d ∧
      ∀ y ∈ Icc (o.x - d) (o.x + d), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R) ∧ y ∉ o.word.marks) :=
  Classical.epsilon_spec (exists_halfWidth hv)

/-- The bump on the anchoring interval. -/
theorem bump_spec {o : Opening} (hv : o.valid) :
    let δ := Classical.epsilon fun d : ℝ => 0 < d ∧
      ∀ y ∈ Icc (o.x - d) (o.x + d), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R) ∧ y ∉ o.word.marks
    o.interval = Ioo (o.x - δ) (o.x + δ) ∧ HalfWidth o δ ∧
    smoothReal (bumpIn o.interval) ∧ HasCompactSupport (bumpIn o.interval) ∧
      tsupport (bumpIn o.interval) ⊆ o.interval ∧ (∀ x, 0 ≤ bumpIn o.interval x) ∧
      (∫ x, bumpIn o.interval x) = 1 := by
  intro δ
  have hδ := halfWidth_spec hv
  have hI : o.interval = Ioo (o.x - δ) (o.x + δ) := rfl
  refine ⟨hI, hδ, ?_⟩
  let b : ContDiffBump o.x := ⟨δ / 4, δ / 2, by linarith [hδ.1], by linarith [hδ.1]⟩
  refine Classical.epsilon_spec (p := fun f : ℝ → ℝ => smoothReal f ∧ HasCompactSupport f ∧
    tsupport f ⊆ o.interval ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1)
    ⟨b.normed volume, b.contDiff_normed (n := ⊤), b.hasCompactSupport_normed, ?_,
      b.nonneg_normed, b.integral_normed⟩
  rw [b.tsupport_normed_eq, Real.closedBall_eq_Icc, hI]
  intro y hy
  have h1 : o.x - b.rOut ≤ y := hy.1
  have h2 : y ≤ o.x + b.rOut := hy.2
  have h3 : b.rOut = δ / 2 := rfl
  rw [h3] at h1 h2
  exact ⟨by linarith [hδ.1], by linarith [hδ.1]⟩

/-! ### The bank test -/

/-- The function behind the bank test. -/
def bankFun (ψ : ℝ → ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  ψ z.re * (2 : ℝ) ^ n * bumpIn (Ioo (1 / 2) 1) ((2 : ℝ) ^ n * z.im)

theorem tsupport_bankFun (ψ : ℝ → ℝ) (n : ℕ) :
    tsupport (bankFun ψ n) ⊆
      {z | z.re ∈ tsupport ψ ∧ (2 : ℝ) ^ n * z.im ∈ tsupport (bumpIn (Ioo (1 / 2) 1))} := by
  have hc1 : IsClosed {z : ℂ | z.re ∈ tsupport ψ} :=
    (isClosed_tsupport ψ).preimage Complex.continuous_re
  have hc2 : IsClosed {z : ℂ | (2 : ℝ) ^ n * z.im ∈ tsupport (bumpIn (Ioo (1 / 2) 1))} :=
    (isClosed_tsupport _).preimage (continuous_const.mul Complex.continuous_im)
  refine closure_minimal (fun z hz => ⟨?_, ?_⟩) (hc1.inter hc2)
  · by_contra h
    apply hz
    show bankFun ψ n z = 0
    unfold bankFun
    rw [image_eq_zero_of_notMem_tsupport h, zero_mul, zero_mul]
  · by_contra h
    apply hz
    show bankFun ψ n z = 0
    unfold bankFun
    rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

theorem integral_bankFun {ψ : ℝ → ℝ} (hψ : (∫ x, ψ x) = 1) (n : ℕ) :
    (∫ z, bankFun ψ n z) = 1 := by
  have hb := N26_6.bumpIn_spec
  set b := bumpIn (Ioo (1 / 2 : ℝ) 1)
  have hmp := Complex.volume_preserving_equiv_real_prod
  have e1 : (∫ z, bankFun ψ n z) = ∫ q : ℝ × ℝ, ψ q.1 * ((2 : ℝ) ^ n * b ((2 : ℝ) ^ n * q.2)) := by
    rw [← hmp.integral_comp Complex.measurableEquivRealProd.measurableEmbedding]
    congr 1
    funext z
    simp only [bankFun, Complex.measurableEquivRealProd_apply]
    ring
  rw [e1, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_mul (f := ψ) (g := fun y => (2 : ℝ) ^ n * b ((2 : ℝ) ^ n * y)), hψ,
    one_mul, integral_const_mul, Measure.integral_comp_mul_left (fun y => b y), hb.2.2.2.2]
  have : (0 : ℝ) < 2 ^ n := by positivity
  rw [abs_inv, abs_of_pos this, smul_eq_mul, mul_one, mul_inv_cancel₀ this.ne']

theorem isOpen_H : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im

theorem points_hCap (r : ℝ) : points (hCap r) = halfDisk r := by
  show interior (halfDisk r) = halfDisk r
  exact (isOpen_H.inter Metric.isOpen_ball).interior_eq

/-- The chosen smooth test is the prescribed bank function for all sufficiently large n. -/
theorem eventually_bankTest_eq_bankFun {o : Opening} (hv : o.valid) :
    ∀ᶠ n in atTop, (bankTest (hCap (2 * o.R)) (bumpIn o.interval) n : ℂ → ℝ) =
      bankFun (bumpIn o.interval) n := by
  obtain ⟨hI, hδ, hsm, hcs, hts, -, -⟩ := bump_spec hv
  set δ := Classical.epsilon fun d : ℝ => 0 < d ∧
      ∀ y ∈ Icc (o.x - d) (o.x + d), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R) ∧ y ∉ o.word.marks
  set ψ := bumpIn o.interval
  have hb := N26_6.bumpIn_spec
  -- a bound `M < 2R` for the real parts of the support
  obtain ⟨M, hM0, hM, hM2⟩ : ∃ M, 0 ≤ M ∧ (∀ y ∈ tsupport ψ, |y| ≤ M) ∧ M < 2 * o.R := by
    have hK : IsCompact (tsupport ψ) := hcs
    rcases (tsupport ψ).eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, by simp [he], by linarith [hv.2.1]⟩
    obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn hne continuous_abs.continuousOn
    refine ⟨|y₀|, abs_nonneg _, fun y hy => hmax hy, ?_⟩
    have := hts hy₀
    rw [hI] at this
    exact (hδ.2 y₀ ⟨this.1.le, this.2.le⟩).1.2
  have hgap : 0 < (2 * o.R) ^ 2 - M ^ 2 := by nlinarith [hv.2.1]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / ((2 * o.R) ^ 2 - M ^ 2) < (2 : ℝ) ^ N :=
    pow_unbounded_of_one_lt _ (by norm_num)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hdn : (2 : ℝ) ^ N ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hd : (0 : ℝ) < 2 ^ n := by positivity
  -- smoothness, compact support and support in the cap
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bankFun ψ n) := by
    unfold bankFun
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => ψ z.re :=
      hsm.comp Complex.reCLM.contDiff
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ =>
        bumpIn (Ioo (1 / 2) 1) ((2 : ℝ) ^ n * z.im) :=
      hb.1.comp (contDiff_const.mul Complex.imCLM.contDiff)
    exact (h1.mul contDiff_const).mul h2
  have hsub : tsupport (bankFun ψ n) ⊆ halfDisk (2 * o.R) := by
    intro z hz
    obtain ⟨hre, him⟩ := tsupport_bankFun ψ n hz
    have him' := hb.2.2.1 him
    have hpos : 0 < z.im := by
      have := him'.1
      by_contra h
      push Not at h
      nlinarith
    have hle : z.im ≤ 1 / 2 ^ n := by
      rw [le_div_iff₀ hd]; nlinarith [him'.2]
    refine ⟨hpos, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hre' := hM _ hre
    have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h1 : z.re ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre' 2
    have h2 : z.im ^ 2 < (2 * o.R) ^ 2 - M ^ 2 := by
      have hi1 : z.im ≤ 1 := by
        have : (1 : ℝ) / 2 ^ n ≤ 1 := by
          rw [div_le_one hd]; exact one_le_pow₀ (by norm_num)
        linarith
      have h3 : z.im ^ 2 ≤ z.im := by nlinarith
      have h4 : 1 / (2 : ℝ) ^ n < (2 * o.R) ^ 2 - M ^ 2 := by
        rw [div_lt_iff₀ hd]
        rw [div_lt_iff₀ hgap] at hN
        nlinarith
      linarith
    have : ‖z‖ ^ 2 < (2 * o.R) ^ 2 := by rw [hsq]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith [hv.2.1]) this
  have hcpt : HasCompactSupport (bankFun ψ n) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ?_
    exact Metric.isBounded_ball.subset (hsub.trans inter_subset_right)
  have hsupp : tsupport (bankFun ψ n) ⊆ points (hCap (2 * o.R)) := by
    rw [points_hCap]; exact hsub
  have hval : ∀ z, (bankTest (hCap (2 * o.R)) ψ n : ℂ → ℝ) z = bankFun ψ n z :=
    N4_7Inv.asTest_apply_of _ hsmooth hcpt hsupp
  exact funext hval

/-- For large n the bank tests have integral one. -/
theorem eventually_mass_bankTest {o : Opening} (hv : o.valid) :
    ∀ᶠ n in atTop, mass (bankTest (hCap (2 * o.R)) (bumpIn o.interval) n) = 1 := by
  filter_upwards [eventually_bankTest_eq_bankFun hv] with n hn
  unfold mass
  change (∫ z, (bankTest (hCap (2 * o.R)) (bumpIn o.interval) n : ℂ → ℝ) z) = 1
  rw [hn]
  exact integral_bankFun (bump_spec hv).2.2.2.2.2.2 n

/-- **A reading pins down constant shifts.** -/
theorem reads_shift {o : Opening} (hv : o.valid) {q c : ℝ} {k : Fld (hCap (2 * o.R))}
    (h₁ : o.reads q k) (h₂ : o.reads q (shift k c)) : c = 0 := by
  have hd := h₂.sub h₁
  rw [sub_self] at hd
  have hev : ∀ᶠ n in atTop,
      (shift k c) (bankTest _ (bumpIn o.interval) n) - k (bankTest _ (bumpIn o.interval) n) = c := by
    filter_upwards [eventually_mass_bankTest hv] with n hn
    rw [N25_2Pin.shift_apply, hn]
    ring
  have := tendsto_nhds_unique (hd.congr' hev) tendsto_const_nhds
  exact this.symm

end IGBlueprint.Lib.BankTest
