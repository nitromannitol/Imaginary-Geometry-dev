import IGBlueprint.Lib.PrintedP16LimitBase
import IGBlueprint.Lib.N21_2FinGreenLim

/-! # Green covariances along an increasing sequence of closed connected sets

`K 0 ⊆ K 1 ⊆ ...` are closed connected sets in the plane, and `K 0` has at least two points; they
may be unbounded.  `D` is any open set.  The domains `D \ K n` decrease to `D \ ⋃ n, K n`, which
need not be open; the limit domain is `D \ closure (⋃ n, K n)`.

`zeroSpace U` is the set of smooth functions with compact support inside `U`, and
`gradClosure univ (zeroSpace U)` is the closed span of their gradients in `L²` of the whole plane.
`greenCov U φ φ` (short for `zeroGFFTestCov U φ φ`) is the variance of the Gaussian free field on
`U`, with zero boundary values, tested against `φ`.

`synthLimit`: a vector that belongs to the closed spans of all the domains `D \ K n` belongs to the
closed span of `D \ closure (⋃ n, K n)`.

`greenLimit`: the variances for `D \ K n` converge to the variance for the limit domain.

The case of an initial piece of a ray is in the library, `IGBlueprint.Lib.N29_7.Green.synth` and
`IGBlueprint.Lib.N29_7.Green.greenCov_tendsto`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper QuantumZipper.K3
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.Limit

namespace SynthAux

open IGBlueprint.Lib
open scoped RealInnerProductSpace

/-! ### Elementary geometry -/

theorem tri (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  have h := norm_add_le (a - b) (b - c)
  rwa [sub_add_sub_cancel] at h

theorem mem_cb {z w : ℂ} {r : ℝ} : z ∈ Metric.closedBall w r ↔ ‖z - w‖ ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm]

theorem meas_cb (w : ℂ) (r : ℝ) : MeasurableSet (Metric.closedBall w r) :=
  Metric.isClosed_closedBall.measurableSet

/-- A connected set meets every circle between two of its points. -/
theorem meets {C : Set ℂ} (hC : IsPreconnected C) {a b p : ℂ} (ha : a ∈ C) (hb : b ∈ C) {r : ℝ}
    (h1 : ‖a - p‖ ≤ r) (h2 : r ≤ ‖b - p‖) : ∃ z ∈ C, ‖z - p‖ = r := by
  have hc : Continuous (fun z : ℂ => ‖z - p‖) := (continuous_id.sub continuous_const).norm
  have hr : r ∈ Icc ((fun z : ℂ => ‖z - p‖) a) ((fun z : ℂ => ‖z - p‖) b) := ⟨h1, h2⟩
  obtain ⟨z, hz, hzr⟩ := hC.intermediate_value ha hb hc.continuousOn hr
  exact ⟨z, hz, hzr⟩

/-- **Near one point** of a connected set of zeros, a function is small in the mean square. -/
theorem near_point {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {C : Set ℂ} (hC : IsPreconnected C)
    (h0 : ∀ z ∈ C, f z = 0) {w q : ℂ} (hw : w ∈ C) (hq : q ∈ C) {s : ℝ} (hs : 0 < s)
    (hqw : 30 * s ≤ ‖q - w‖) :
    ∫⁻ z in Metric.closedBall w (6 * s), ENNReal.ofReal (f z ^ 2) ≤
      ENNReal.ofReal (1296 * π ^ 2 * s ^ 2) *
        ∫⁻ z in Metric.closedBall w (30 * s), ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) := by
  have hww : ‖w - w‖ ≤ 12 * s := by rw [sub_self, norm_zero]; positivity
  have hqw2 : 12 * s ≤ ‖q - w‖ := by linarith
  obtain ⟨w', hw', hd⟩ := meets hC hw hq hww hqw2
  have hqw' : 18 * s ≤ ‖q - w'‖ := by
    have h1 := tri q w' w
    linarith
  have hz : ∀ r ∈ Icc (6 * s) (18 * s), ∃ z, ‖z - w'‖ = r ∧ f z = 0 := by
    intro r hr
    have hr0 : ‖w' - w'‖ ≤ r := by rw [sub_self, norm_zero]; linarith [hr.1]
    obtain ⟨z, hz, hzr⟩ := meets hC hw' hq hr0 (hr.2.trans hqw')
    exact ⟨z, hzr, h0 z hz⟩
  have hs6 : 0 < 6 * s := by positivity
  have hP := N4_5P.circle_poincare hf w' hs6 hz
  have h1 : Metric.closedBall w (6 * s) ⊆ N4_5P.ann w' (6 * s) (18 * s) := by
    intro z hz1
    have hz2 : ‖z - w‖ ≤ 6 * s := mem_cb.1 hz1
    have h2 := tri w' z w
    have h3 := tri z w w'
    rw [norm_sub_rev w' z] at h2
    rw [norm_sub_rev w w'] at h3
    exact ⟨by linarith, by linarith⟩
  have h2 : N4_5P.ann w' (6 * s) (18 * s) ⊆ Metric.closedBall w (30 * s) := by
    intro z hz1
    have hz2 : ‖z - w'‖ ≤ 18 * s := hz1.2
    have h3 := tri z w' w
    exact mem_cb.2 (by linarith)
  have e : 4 * π ^ 2 * (18 * s) ^ 2 = 1296 * π ^ 2 * s ^ 2 := by ring
  rw [e] at hP
  exact (lintegral_mono_set h1).trans (hP.trans (mul_le_mul' le_rfl (lintegral_mono_set h2)))

/-! ### A finite net -/

/-- The cell of a point in the square grid of mesh `s`. -/
def cell (s : ℝ) (z : ℂ) : ℤ × ℤ := (⌊z.re / s⌋, ⌊z.im / s⌋)

theorem cell_close {s : ℝ} (hs : 0 < s) {z w : ℂ} (h : cell s z = cell s w) :
    ‖z - w‖ < 3 / 2 * s := by
  have h1 : ⌊z.re / s⌋ = ⌊w.re / s⌋ := congrArg Prod.fst h
  have h2 : ⌊z.im / s⌋ = ⌊w.im / s⌋ := congrArg Prod.snd h
  have aux : ∀ x y : ℝ, ⌊x / s⌋ = ⌊y / s⌋ → (x - y) ^ 2 < s ^ 2 := by
    intro x y hxy
    have h3 := Int.abs_sub_lt_one_of_floor_eq_floor hxy
    rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h3
    have h4 := pow_lt_pow_left₀ h3 (abs_nonneg _) two_ne_zero
    rwa [sq_abs] at h4
  have b1 := aux _ _ h1
  have b2 := aux _ _ h2
  have e : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  by_contra hc
  have h0 : (0 : ℝ) ≤ 3 / 2 * s := by positivity
  have h5 := pow_le_pow_left₀ h0 (not_lt.1 hc) 2
  have h6 : (3 / 2 * s) ^ 2 = 9 / 4 * s ^ 2 := by ring
  have h7 : 0 ≤ s ^ 2 := sq_nonneg s
  linarith

theorem cell_finite {s : ℝ} (hs : 0 < s) {A : Set ℂ} (hA : Bornology.IsBounded A) :
    (cell s '' A).Finite := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall 0
  refine ((Set.finite_Icc ⌊-R / s⌋ ⌊R / s⌋).prod (Set.finite_Icc ⌊-R / s⌋ ⌊R / s⌋)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  have h : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hR hz)
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans h)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans h)
  have m1 : ⌊z.re / s⌋ ∈ Icc ⌊-R / s⌋ ⌊R / s⌋ :=
    ⟨Int.floor_le_floor (div_le_div_of_nonneg_right h1.1 hs.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right h1.2 hs.le)⟩
  have m2 : ⌊z.im / s⌋ ∈ Icc ⌊-R / s⌋ ⌊R / s⌋ :=
    ⟨Int.floor_le_floor (div_le_div_of_nonneg_right h2.1 hs.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right h2.2 hs.le)⟩
  exact ⟨m1, m2⟩

theorem floor_close {s : ℝ} (hs : 0 < s) {x y : ℝ} (h : |x - y| ≤ 30 * s) :
    ⌊y / s⌋ - 30 ≤ ⌊x / s⌋ ∧ ⌊x / s⌋ ≤ ⌊y / s⌋ + 30 := by
  have aux : ∀ a b : ℝ, a - b ≤ 30 * s → ⌊a / s⌋ - 30 ≤ ⌊b / s⌋ := by
    intro a b hab
    have e : b / s * s = b := div_mul_cancel₀ b hs.ne'
    have h1 : a / s ≤ b / s + 30 := by
      rw [div_le_iff₀ hs, add_mul, e]; linarith
    have h2 := Int.floor_le (a / s)
    refine Int.le_floor.2 ?_
    push_cast
    linarith
  have h1 := abs_le.1 h
  have c1 := aux x y h1.2
  have c2 := aux y x (by linarith [h1.1])
  exact ⟨c2, by linarith⟩

theorem card_61 (a : ℤ) : (Finset.Icc (a - 30) (a + 30)).card = 61 := by
  rw [Int.card_Icc]; omega

/-- **A finite net** in one of the sets, close to a bounded part of the closure of the union, with
a bounded number of points near any given point. -/
theorem net {K : ℕ → Set ℂ} (hm : Monotone K) {E : Set ℂ} (hE : Bornology.IsBounded E)
    (hEK : E ⊆ closure (⋃ n, K n)) {s : ℝ} (hs : 0 < s) :
    ∃ (G : Finset ℂ) (N : ℕ), (∀ w ∈ G, w ∈ K N) ∧ (∀ e ∈ E, ∃ w ∈ G, ‖e - w‖ < 2 * s) ∧
      ∀ p : ℂ, (G.filter fun w => ‖w - p‖ ≤ 30 * s).card ≤ 3721 := by
  obtain ⟨A, hAdef⟩ : ∃ A : Set ℂ, ∀ z, z ∈ A ↔ (z ∈ (⋃ n, K n) ∧ ∃ e ∈ E, ‖z - e‖ < s / 2) :=
    ⟨{z | z ∈ (⋃ n, K n) ∧ ∃ e ∈ E, ‖z - e‖ < s / 2}, fun _ => Iff.rfl⟩
  have hA : Bornology.IsBounded A := by
    obtain ⟨R, hR⟩ := hE.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R + s)).subset fun z hz => ?_
    obtain ⟨_, e, he, hze⟩ := (hAdef z).1 hz
    have h1 : ‖e‖ ≤ R := mem_closedBall_zero_iff.1 (hR he)
    have h2 : ‖z‖ ≤ ‖e‖ + ‖z - e‖ := norm_le_insert' _ _
    exact mem_closedBall_zero_iff.2 (by linarith)
  obtain ⟨G₀, hG₀A, hG₀⟩ := Set.exists_subset_bijOn A (cell s)
  have hfin : G₀.Finite := by
    refine Set.Finite.of_finite_image (f := cell s) ?_ hG₀.injOn
    rw [hG₀.image_eq]
    exact cell_finite hs hA
  have hmem : ∀ w ∈ hfin.toFinset, ∃ n, w ∈ K n := fun w hw =>
    mem_iUnion.1 ((hAdef w).1 (hG₀A (hfin.mem_toFinset.1 hw))).1
  choose! n hn using hmem
  refine ⟨hfin.toFinset, hfin.toFinset.sup n, fun w hw => hm (Finset.le_sup hw) (hn w hw), ?_, ?_⟩
  · intro e he
    obtain ⟨z, hz, hze⟩ := Metric.mem_closure_iff.1 (hEK he) (s / 2) (by positivity)
    rw [dist_eq_norm] at hze
    have hzA : z ∈ A := (hAdef z).2 ⟨hz, e, he, by rwa [norm_sub_rev]⟩
    obtain ⟨w, hw, hwz⟩ := hG₀.surjOn (mem_image_of_mem (cell s) hzA)
    refine ⟨w, hfin.mem_toFinset.2 hw, ?_⟩
    have h1 := cell_close hs hwz.symm
    have h2 := tri e z w
    linarith
  · intro p
    have ht : (Finset.Icc (⌊p.re / s⌋ - 30) (⌊p.re / s⌋ + 30) ×ˢ
        Finset.Icc (⌊p.im / s⌋ - 30) (⌊p.im / s⌋ + 30)).card = 3721 := by
      have h1 := card_61 ⌊p.re / s⌋
      have h2 := card_61 ⌊p.im / s⌋
      have h3 : (61 : ℕ) * 61 = 3721 := by norm_num
      exact (Finset.card_product _ _).trans ((congrArg₂ (fun i j : ℕ => i * j) h1 h2).trans h3)
    refine (Finset.card_le_card_of_injOn (cell s) ?_ ?_).trans ht.le
    · intro w hw
      have hw2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
      have r1 : |w.re - p.re| ≤ 30 * s := by
        rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hw2
      have r2 : |w.im - p.im| ≤ 30 * s := by
        rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hw2
      exact Finset.mem_coe.2 (Finset.mem_product.2
        ⟨Finset.mem_Icc.2 (floor_close hs r1), Finset.mem_Icc.2 (floor_close hs r2)⟩)
    · intro w hw w' hw' h
      exact hG₀.injOn (hfin.mem_toFinset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).1)
        (hfin.mem_toFinset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hw')).1) h

/-! ### The cut-off near the net -/

/-- One off the balls about the points of `G`, zero near these points. -/
def prd (G : Finset ℂ) (b : ℝ) (z : ℂ) : ℝ := ∏ w ∈ G, (1 - N4_5P.bump w b z)

theorem contDiff_prd (G : Finset ℂ) (b : ℝ) {n : ℕ∞} : ContDiff ℝ n (prd G b) := by
  have h : ContDiff ℝ n fun z => ∏ w ∈ G, (1 - N4_5P.bump w b z) :=
    contDiff_prod fun w _ => contDiff_const.sub (N4_5P.contDiff_bump w b)
  exact h

theorem prd_nonneg (G : Finset ℂ) (b : ℝ) (z : ℂ) : 0 ≤ prd G b z :=
  Finset.prod_nonneg fun w _ => sub_nonneg.2 (N4_5P.bump_le_one w b z)

theorem prd_le_one (G : Finset ℂ) (b : ℝ) (z : ℂ) : prd G b z ≤ 1 :=
  Finset.prod_le_one₀ (fun w _ => sub_nonneg.2 (N4_5P.bump_le_one w b z))
    fun w _ => sub_le_self 1 (N4_5P.bump_nonneg w b z)

theorem prd_eq_one {G : Finset ℂ} {b : ℝ} (hb : 0 < b) {z : ℂ} (h : ∀ w ∈ G, b ≤ ‖z - w‖) :
    prd G b z = 1 :=
  Finset.prod_eq_one fun w hw => by rw [N4_5P.bump_of_ge hb (h w hw), sub_zero]

theorem prd_eq_zero {G : Finset ℂ} {b : ℝ} (hb : 0 < b) {z w : ℂ} (hw : w ∈ G)
    (h : ‖z - w‖ ≤ b / 2) : prd G b z = 0 :=
  Finset.prod_eq_zero hw (by rw [N4_5P.bump_of_le hb h, sub_self])

theorem norm_fderiv_prd_le (G : Finset ℂ) (b : ℝ) (z : ℂ) :
    ‖fderiv ℝ (prd G b) z‖ ≤ ∑ w ∈ G, ‖fderiv ℝ (N4_5P.bump w b) z‖ := by
  induction G using Finset.induction_on with
  | empty =>
    have e : prd ∅ b = fun _ => (1 : ℝ) := by
      funext x; simp only [prd, Finset.prod_empty]
    rw [e, fderiv_const_apply, norm_zero, Finset.sum_empty]
  | insert a G ha ih =>
    have e : prd (insert a G) b = (fun x => 1 - N4_5P.bump a b x) * prd G b := by
      funext x; simp only [prd, Pi.mul_apply, Finset.prod_insert ha]
    have d1 : DifferentiableAt ℝ (fun x => 1 - N4_5P.bump a b x) z :=
      ((N4_5P.contDiff_bump (n := 1) a b).differentiable one_ne_zero z).const_sub 1
    have d2 : DifferentiableAt ℝ (prd G b) z :=
      (contDiff_prd (n := 1) G b).differentiable one_ne_zero z
    have h1 : fderiv ℝ (fun x => 1 - N4_5P.bump a b x) z = -fderiv ℝ (N4_5P.bump a b) z :=
      fderiv_const_sub 1
    have a1 : ‖1 - N4_5P.bump a b z‖ ≤ 1 := by
      have b1 := N4_5P.bump_nonneg a b z
      have b2 := N4_5P.bump_le_one a b z
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have a2 : ‖prd G b z‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (prd_nonneg G b z)]
      exact prd_le_one G b z
    have h2 : fderiv ℝ ((fun x => 1 - N4_5P.bump a b x) * prd G b) z =
        (1 - N4_5P.bump a b z) • fderiv ℝ (prd G b) z +
          prd G b z • (-fderiv ℝ (N4_5P.bump a b) z) := by
      rw [fderiv_mul d1 d2, h1]
    rw [e, h2, Finset.sum_insert ha]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_neg]
    have c1 := mul_le_mul a1 ih (norm_nonneg _) zero_le_one
    have c2 := mul_le_mul_of_nonneg_right a2 (norm_nonneg (fderiv ℝ (N4_5P.bump a b) z))
    linarith

theorem norm_fderiv_prd_bound {G : Finset ℂ} {s : ℝ} (hs : 0 < s) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t, |deriv N4_5P.cut t| ≤ M)
    (hG : ∀ p : ℂ, (G.filter fun w => ‖w - p‖ ≤ 30 * s).card ≤ 3721) (z : ℂ) :
    ‖fderiv ℝ (prd G (6 * s)) z‖ ≤ 3721 * (M / (3 * s)) := by
  have hb : 0 < 6 * s := by positivity
  have hq : 0 ≤ M / (3 * s) := by positivity
  refine (norm_fderiv_prd_le G _ z).trans ?_
  have e : ∑ w ∈ G.filter (fun w => ‖w - z‖ ≤ 30 * s), ‖fderiv ℝ (N4_5P.bump w (6 * s)) z‖ =
      ∑ w ∈ G, ‖fderiv ℝ (N4_5P.bump w (6 * s)) z‖ := by
    refine Finset.sum_filter_of_ne fun w _ hne => ?_
    by_contra hc
    have h1 : 6 * s < ‖z - w‖ := by rw [norm_sub_rev]; linarith [not_le.1 hc]
    have h4 : ‖fderiv ℝ (N4_5P.bump w (6 * s)) z‖ = 0 := by
      rw [N4_5P.fderiv_bump_eq_zero hb (Or.inr h1), norm_zero]
    exact hne h4
  rw [← e]
  have h2 : ∀ w ∈ G.filter (fun w => ‖w - z‖ ≤ 30 * s),
      ‖fderiv ℝ (N4_5P.bump w (6 * s)) z‖ ≤ M / (3 * s) := by
    intro w _
    refine (N4_5P.norm_fderiv_bump_le hb hM z).trans (le_of_eq ?_)
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  have h3 := Finset.sum_le_card_nsmul _ _ _ h2
  rw [nsmul_eq_mul] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ hq)
  exact_mod_cast hG z

theorem fderiv_prd_eq_zero {G : Finset ℂ} {b : ℝ} (hb : 0 < b) {z : ℂ}
    (h : ∀ w ∈ G, b < ‖z - w‖) : fderiv ℝ (prd G b) z = 0 := by
  have h1 : ∑ w ∈ G, ‖fderiv ℝ (N4_5P.bump w b) z‖ = 0 :=
    Finset.sum_eq_zero fun w hw => by
      rw [N4_5P.fderiv_bump_eq_zero hb (Or.inr (h w hw)), norm_zero]
  have h2 := norm_fderiv_prd_le G b z
  rw [h1] at h2
  exact norm_eq_zero.1 (le_antisymm h2 (norm_nonneg _))

/-- The cut-off: one near the points of `G`, zero off the balls about them. -/
def cvr (G : Finset ℂ) (s : ℝ) (z : ℂ) : ℝ := 1 - prd G (6 * s) z

theorem contDiff_cvr (G : Finset ℂ) (s : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cvr G s) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z => 1 - prd G (6 * s) z :=
    contDiff_const.sub (contDiff_prd G (6 * s))
  exact h

theorem fderiv_cvr (G : Finset ℂ) (s : ℝ) (z : ℂ) :
    fderiv ℝ (cvr G s) z = -fderiv ℝ (prd G (6 * s)) z := by
  have h : fderiv ℝ (fun z => 1 - prd G (6 * s) z) z = -fderiv ℝ (prd G (6 * s)) z :=
    fderiv_const_sub 1
  exact h

/-- The balls about the points of the net. -/
def tub (G : Finset ℂ) (s : ℝ) : Set ℂ := ⋃ w ∈ G, Metric.closedBall w (6 * s)

theorem measurableSet_tub (G : Finset ℂ) (s : ℝ) : MeasurableSet (tub G s) :=
  Finset.measurableSet_biUnion G fun w _ => meas_cb w (6 * s)

theorem off_tub {G : Finset ℂ} {s : ℝ} {z : ℂ} (hz : z ∉ tub G s) :
    ∀ w ∈ G, 6 * s < ‖z - w‖ := by
  intro w hw
  by_contra hc
  exact hz (mem_iUnion₂.2 ⟨w, hw, mem_cb.2 (not_lt.1 hc)⟩)

/-! ### The energy bounds -/

theorem lintegral_balls_le (G : Finset ℂ) (B : ℂ → Set ℂ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in ⋃ w ∈ G, B w, g z ≤ ∑ w ∈ G, ∫⁻ z in B w, g z := by
  induction G using Finset.induction_on with
  | empty => simp
  | insert a G ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

theorem lintegral_tub {G : Finset ℂ} {s : ℝ} (hs : 0 < s)
    (hG : ∀ p : ℂ, (G.filter fun w => ‖w - p‖ ≤ 30 * s).card ≤ 3721)
    {C : Set ℂ} (hC : IsPreconnected C) (hGC : ∀ w ∈ G, w ∈ C) {q₀ q₁ : ℂ} (h0 : q₀ ∈ C)
    (h1 : q₁ ∈ C) (hq : 60 * s ≤ ‖q₁ - q₀‖) {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    (hu0 : ∀ z ∈ C, u z = 0) :
    ∫⁻ z in tub G s, ENNReal.ofReal (u z ^ 2) ≤
      ENNReal.ofReal (1296 * π ^ 2 * s ^ 2 * 3721) *
        ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := by
  have hdc : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℂ → ℝ≥0∞, g1 = fun z => ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : ℂ → ℝ≥0∞, g2 = fun z => ENNReal.ofReal (u z ^ 2) := ⟨_, rfl⟩
  have m1 : Measurable g1 := by
    rw [hg1]; exact ENNReal.measurable_ofReal.comp (hdc.norm.pow 2).measurable
  have a1 : ∀ w ∈ G, ∫⁻ z in Metric.closedBall w (6 * s), g2 z ≤
      ENNReal.ofReal (1296 * π ^ 2 * s ^ 2) * ∫⁻ z in Metric.closedBall w (30 * s), g1 z := by
    intro w hw
    rw [hg1, hg2]
    by_cases h : 30 * s ≤ ‖q₀ - w‖
    · exact near_point hu hC hu0 (hGC w hw) h0 hs h
    · refine near_point hu hC hu0 (hGC w hw) h1 hs ?_
      have h2 := tri q₁ w q₀
      rw [norm_sub_rev w q₀] at h2
      linarith [not_le.1 h]
  have a2 : ∫⁻ z in tub G s, g2 z ≤ ∑ w ∈ G, ∫⁻ z in Metric.closedBall w (6 * s), g2 z :=
    lintegral_balls_le G (fun w => Metric.closedBall w (6 * s)) g2
  have a3 : ∑ w ∈ G, ∫⁻ z in Metric.closedBall w (30 * s), g1 z ≤
      ENNReal.ofReal 3721 * ∫⁻ z, g1 z := by
    have e1 : ∑ w ∈ G, ∫⁻ z in Metric.closedBall w (30 * s), g1 z =
        ∑ w ∈ G, ∫⁻ z, (Metric.closedBall w (30 * s)).indicator g1 z :=
      Finset.sum_congr rfl fun w _ => (lintegral_indicator (meas_cb w (30 * s)) g1).symm
    have e2 : ∑ w ∈ G, ∫⁻ z, (Metric.closedBall w (30 * s)).indicator g1 z =
        ∫⁻ z, ∑ w ∈ G, (Metric.closedBall w (30 * s)).indicator g1 z :=
      (lintegral_finsetSum G fun w _ => m1.indicator (meas_cb w (30 * s))).symm
    rw [e1, e2, ← lintegral_const_mul _ m1]
    refine lintegral_mono fun z => ?_
    have h2 : ∑ w ∈ G, (Metric.closedBall w (30 * s)).indicator g1 z =
        ∑ _w ∈ G.filter (fun w => ‖w - z‖ ≤ 30 * s), g1 z := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : ‖w - z‖ ≤ 30 * s
      · have hm : z ∈ Metric.closedBall w (30 * s) := mem_cb.2 (by rwa [norm_sub_rev])
        rw [ite_eq_left h, indicator_of_mem hm]
      · have hm : z ∉ Metric.closedBall w (30 * s) := fun hc =>
          h (by rw [norm_sub_rev]; exact mem_cb.1 hc)
        rw [ite_eq_right h, indicator_of_notMem hm]
    show ∑ w ∈ G, (Metric.closedBall w (30 * s)).indicator g1 z ≤ ENNReal.ofReal 3721 * g1 z
    rw [h2, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hG z)
  have a4 : ∑ w ∈ G, ∫⁻ z in Metric.closedBall w (6 * s), g2 z ≤
      ENNReal.ofReal (1296 * π ^ 2 * s ^ 2) *
        ∑ w ∈ G, ∫⁻ z in Metric.closedBall w (30 * s), g1 z := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum a1
  have a5 : ENNReal.ofReal (1296 * π ^ 2 * s ^ 2 * 3721) =
      ENNReal.ofReal (1296 * π ^ 2 * s ^ 2) * ENNReal.ofReal 3721 :=
    ENNReal.ofReal_mul (by positivity)
  have a6 : ∫⁻ z in tub G s, g2 z ≤
      ENNReal.ofReal (1296 * π ^ 2 * s ^ 2 * 3721) * ∫⁻ z, g1 z := by
    rw [a5, mul_assoc]
    exact a2.trans (a4.trans (mul_le_mul' le_rfl a3))
  rw [hg1, hg2] at a6
  exact a6

theorem int_le {F Q : ℂ → ℝ} (hF : Integrable F) (hQ : Integrable Q) (hF0 : ∀ z, 0 ≤ F z)
    (hQ0 : ∀ z, 0 ≤ Q z) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ z, ENNReal.ofReal (F z) ≤ ENNReal.ofReal c * ∫⁻ z, ENNReal.ofReal (Q z)) :
    ∫ z, F z ≤ c * ∫ z, Q z := by
  rw [← ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ hF0),
    ← ofReal_integral_eq_lintegral_ofReal hQ (ae_of_all _ hQ0), ← ENNReal.ofReal_mul hc,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (integral_nonneg hQ0))] at h
  exact h

theorem smooth1 {f : ℂ → ℝ} (hf : f ∈ zeroSpace univ) : ContDiff ℝ 1 f :=
  (N24_4.ground_space univ).smooth f hf

theorem energy_int {f : ℂ → ℝ} (hf : f ∈ zeroSpace univ) :
    Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := by
  have h := (N24_4.ground_space univ).energy f hf
  rwa [integrableOn_univ] at h

theorem sq_int {f : ℂ → ℝ} (hf : f ∈ zeroSpace univ) : Integrable fun z => f z ^ 2 :=
  (N24_4.compact_mem hf.1.continuous hf.2.1).integrable_sq

/-- **The cut-off product** of a function with zeros on a connected set through the net. -/
theorem cut_bounds {G : Finset ℂ} {s : ℝ} (hs : 0 < s)
    (hG : ∀ p : ℂ, (G.filter fun w => ‖w - p‖ ≤ 30 * s).card ≤ 3721)
    {C : Set ℂ} (hC : IsPreconnected C) (hGC : ∀ w ∈ G, w ∈ C) {q₀ q₁ : ℂ} (h0 : q₀ ∈ C)
    (h1 : q₁ ∈ C) (hq : 60 * s ≤ ‖q₁ - q₀‖) {k : ℝ}
    (hk : ∀ z, ‖fderiv ℝ (prd G (6 * s)) z‖ ≤ k) {u : ℂ → ℝ} (hu : u ∈ zeroSpace univ)
    (hu0 : ∀ z ∈ C, u z = 0) :
    (∫ z, (u * cvr G s) z ^ 2 ≤ 1296 * π ^ 2 * s ^ 2 * 3721 * ∫ z, ‖fderiv ℝ u z‖ ^ 2) ∧
      ∫ z, ‖fderiv ℝ (u * cvr G s) z‖ ^ 2 ≤
        (2 + 2 * k ^ 2 * (1296 * π ^ 2 * s ^ 2 * 3721)) * ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
  have hu1 := smooth1 hu
  have hb : 0 < 6 * s := by positivity
  have hg : u * cvr G s ∈ zeroSpace univ := N4_5Q.mem_zeroSpace_mul hu (contDiff_cvr G s)
  have hT := measurableSet_tub G s
  have hP := lintegral_tub hs hG hC hGC h0 h1 hq hu1 hu0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1296 * π ^ 2 * s ^ 2 * 3721 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  rw [← hc] at hP ⊢
  have hv0 : ∀ z, z ∉ tub G s → cvr G s z = 0 := fun z hz => by
    have h2 := prd_eq_one hb fun w hw => (off_tub hz w hw).le
    show 1 - prd G (6 * s) z = 0
    rw [h2, sub_self]
  have hv1 : ∀ z, |cvr G s z| ≤ 1 := fun z => by
    have b1 := prd_nonneg G (6 * s) z
    have b2 := prd_le_one G (6 * s) z
    show |1 - prd G (6 * s) z| ≤ 1
    rw [abs_le]
    constructor <;> linarith
  have hd0 : ∀ z, z ∉ tub G s → fderiv ℝ (cvr G s) z = 0 := fun z hz => by
    rw [fderiv_cvr, fderiv_prd_eq_zero hb (off_tub hz), neg_zero]
  have hd1 : ∀ z, ‖fderiv ℝ (cvr G s) z‖ ≤ k := fun z => by
    rw [fderiv_cvr, norm_neg]; exact hk z
  have hdc : Continuous (fderiv ℝ u) := hu1.continuous_fderiv one_ne_zero
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℂ → ℝ≥0∞, g1 = fun z => ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : ℂ → ℝ≥0∞, g2 = fun z => ENNReal.ofReal (u z ^ 2) := ⟨_, rfl⟩
  have e1 : ∀ z, g1 z = ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := fun z => by rw [hg1]
  have e2 : ∀ z, g2 z = ENNReal.ofReal (u z ^ 2) := fun z => by rw [hg2]
  have m1 : Measurable g1 := by
    rw [hg1]; exact ENNReal.measurable_ofReal.comp (hdc.norm.pow 2).measurable
  have m2 : Measurable g2 := by
    rw [hg2]; exact ENNReal.measurable_ofReal.comp (hu1.continuous.pow 2).measurable
  have hP' : ∫⁻ z in tub G s, g2 z ≤ ENNReal.ofReal c * ∫⁻ z, g1 z := by
    rw [hg1, hg2]; exact hP
  constructor
  · refine int_le (sq_int hg) (energy_int hu) (fun z => sq_nonneg _) (fun z => sq_nonneg _) hc0 ?_
    have hpt : ∀ z, ENNReal.ofReal ((u * cvr G s) z ^ 2) ≤ (tub G s).indicator g2 z := by
      intro z
      by_cases hz : z ∈ tub G s
      · rw [indicator_of_mem hz, e2]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : (u * cvr G s) z = u z * cvr G s z := rfl
        have h4 : cvr G s z ^ 2 ≤ 1 := by
          have h5 := pow_le_pow_left₀ (abs_nonneg _) (hv1 z) 2
          rwa [sq_abs, one_pow] at h5
        rw [h3, mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) h4
      · have h3 : (u * cvr G s) z = 0 := by
          show u z * cvr G s z = 0
          rw [hv0 z hz, mul_zero]
        have h4 : ENNReal.ofReal ((u * cvr G s) z ^ 2) = 0 := by
          rw [h3, zero_pow two_ne_zero, ENNReal.ofReal_zero]
        simp only [h4, zero_le]
    have h6 := lintegral_mono (μ := volume) hpt
    rw [lintegral_indicator hT] at h6
    rw [hg1] at hP'
    exact h6.trans hP'
  · have hc1 : 0 ≤ 2 + 2 * k ^ 2 * c := by positivity
    refine int_le (energy_int hg) (energy_int hu) (fun z => sq_nonneg _) (fun z => sq_nonneg _)
      hc1 ?_
    have hpt : ∀ z, ENNReal.ofReal (‖fderiv ℝ (u * cvr G s) z‖ ^ 2) ≤
        ENNReal.ofReal 2 * g1 z + ENNReal.ofReal (2 * k ^ 2) * (tub G s).indicator g2 z := by
      intro z
      have hD : fderiv ℝ (u * cvr G s) z =
          u z • fderiv ℝ (cvr G s) z + cvr G s z • fderiv ℝ u z :=
        fderiv_mul (hu1.differentiable one_ne_zero z)
          ((contDiff_cvr G s).differentiable (by simp) z)
      have hn : ‖fderiv ℝ (u * cvr G s) z‖ ≤
          |u z| * ‖fderiv ℝ (cvr G s) z‖ + ‖fderiv ℝ u z‖ := by
        rw [hD]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h3 := mul_le_mul_of_nonneg_right (hv1 z) (norm_nonneg (fderiv ℝ u z))
        rw [one_mul] at h3
        linarith
      by_cases hz : z ∈ tub G s
      · have h3 : ‖fderiv ℝ (u * cvr G s) z‖ ≤ |u z| * k + ‖fderiv ℝ u z‖ := by
          have h4 := mul_le_mul_of_nonneg_left (hd1 z) (abs_nonneg (u z))
          linarith
        have h5 : ‖fderiv ℝ (u * cvr G s) z‖ ^ 2 ≤
            2 * ‖fderiv ℝ u z‖ ^ 2 + 2 * k ^ 2 * u z ^ 2 := by
          have h6 := pow_le_pow_left₀ (norm_nonneg _) h3 2
          have h7 : 0 ≤ (|u z| * k - ‖fderiv ℝ u z‖) ^ 2 := sq_nonneg _
          have h8 : (|u z| * k + ‖fderiv ℝ u z‖) ^ 2 + (|u z| * k - ‖fderiv ℝ u z‖) ^ 2 =
              2 * ‖fderiv ℝ u z‖ ^ 2 + 2 * k ^ 2 * |u z| ^ 2 := by ring
          rw [sq_abs] at h8
          linarith
        rw [indicator_of_mem hz, e1, e2, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal h5
      · have h3 : ‖fderiv ℝ (u * cvr G s) z‖ ≤ ‖fderiv ℝ u z‖ := by
          rwa [hd0 z hz, norm_zero, mul_zero, zero_add] at hn
        have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        have h5 : ‖fderiv ℝ (u * cvr G s) z‖ ^ 2 ≤ 2 * ‖fderiv ℝ u z‖ ^ 2 := by
          have h6 : 0 ≤ ‖fderiv ℝ u z‖ ^ 2 := sq_nonneg _
          linarith
        rw [indicator_of_notMem hz, mul_zero, add_zero, e1, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal h5
    have h6 := lintegral_mono (μ := volume) hpt
    rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1,
      lintegral_const_mul _ (m2.indicator hT), lintegral_indicator hT] at h6
    refine h6.trans ?_
    have h7 : ENNReal.ofReal (2 + 2 * k ^ 2 * c) =
        ENNReal.ofReal 2 + ENNReal.ofReal (2 * k ^ 2) * ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    have h8 : ENNReal.ofReal 2 * (∫⁻ z, g1 z) +
        ENNReal.ofReal (2 * k ^ 2) * (∫⁻ z in tub G s, g2 z) ≤
          ENNReal.ofReal (2 + 2 * k ^ 2 * c) * ∫⁻ z, g1 z := by
      rw [h7, add_mul, mul_assoc]
      exact add_le_add le_rfl (mul_le_mul' le_rfl hP')
    rw [hg1] at h8 ⊢
    exact h8

/-! ### The same bounds in the gradient space -/

theorem energy_eq {f : ℂ → ℝ} (hf : f ∈ zeroSpace univ) :
    ∫ z, ‖fderiv ℝ f z‖ ^ 2 = 2 * π * ‖gradFeat univ f‖ ^ 2 := by
  have h2 : (2 * π : ℝ) ≠ 0 := by positivity
  rw [N29_7.Green.norm_plane_sq hf, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]

theorem norm_le_of_energy {f g : ℂ → ℝ} (hf : f ∈ zeroSpace univ) (hg : g ∈ zeroSpace univ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∫ z, ‖fderiv ℝ f z‖ ^ 2 ≤ c * ∫ z, ‖fderiv ℝ g z‖ ^ 2) :
    ‖gradFeat univ f‖ ≤ √c * ‖gradFeat univ g‖ := by
  have hp : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
  have h1 := mul_le_mul_of_nonneg_left h hp
  rw [mul_left_comm, ← N29_7.Green.norm_plane_sq hf, ← N29_7.Green.norm_plane_sq hg] at h1
  refine le_of_sq_le_sq (h1.trans_eq ?_) (by positivity)
  rw [mul_pow, Real.sq_sqrt hc]

/-- A function splits by a cut-off. -/
theorem cut_split {f w : ℂ → ℝ} (hf : f ∈ zeroSpace univ)
    (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w) :
    gradFeat univ f = gradFeat univ (f * fun z => 1 - w z) + gradFeat univ (f * w) := by
  have h1 : (f * fun z => 1 - w z) ∈ zeroSpace univ :=
    N4_5Q.mem_zeroSpace_mul hf (contDiff_const.sub hw)
  have h2 : f * w ∈ zeroSpace univ := N4_5Q.mem_zeroSpace_mul hf hw
  have e : f = (f * fun z => 1 - w z) + f * w := by
    funext z; simp only [Pi.add_apply, Pi.mul_apply]; ring
  have h3 := gradFeat_add (N24_4.ground_space (univ : Set ℂ)) h1 h2
  rw [← e] at h3
  exact h3

open Laplacian in
/-- The pairing with the gradient of a fixed smooth function is bounded by the mean square. -/
theorem ibp {f₀ : ℂ → ℝ} (hf : f₀ ∈ zeroSpace univ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ g ∈ zeroSpace univ,
      |⟪gradFeat univ f₀, gradFeat univ g⟫| ≤ L * √(∫ z, g z ^ 2) := by
  have hc2 : ContDiff ℝ 2 f₀ := hf.1.of_le (by simp)
  have hV := N24_4.ground_space (univ : Set ℂ)
  have hl : MemLp (Δ f₀) 2 volume :=
    N24_4.compact_mem (continuous_laplacian_K3 hc2) (hasCompactSupport_laplacian_K3 hf.2.1)
  refine ⟨(2 * π)⁻¹ * √(∫ z, Δ f₀ z ^ 2), by positivity, fun g hg => ?_⟩
  have h1 := N2_2Ito.abs_integral_mul_le (N24_4.compact_mem hg.1.continuous hg.2.1) hl
  have h2 := LQGMetric.HeatSq.inner_gradFeat_eq (memLp_gradVal (hV.smooth g hg) (hV.energy g hg))
    (memLp_gradVal (hV.smooth f₀ hf) (hV.energy f₀ hf))
  rw [setIntegral_univ, integral_gradInner_eq_neg_integral_mul_laplacian (smooth1 hg) hc2 hf.2.1]
    at h2
  have hp : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
  rw [real_inner_comm, h2, mul_neg, abs_neg, abs_mul, abs_of_nonneg hp]
  calc (2 * π)⁻¹ * |∫ z, g z * Δ f₀ z|
      ≤ (2 * π)⁻¹ * (√(∫ z, g z ^ 2) * √(∫ z, Δ f₀ z ^ 2)) := mul_le_mul_of_nonneg_left h1 hp
    _ = (2 * π)⁻¹ * √(∫ z, Δ f₀ z ^ 2) * √(∫ z, g z ^ 2) := by ring

/-! ### The cut-off at infinity -/

theorem norm_ind_mono {S T : Set ℂ} (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S ⊆ T)
    (y : GradSpace univ) : ‖N29_7.Green.ind hS y‖ ≤ ‖N29_7.Green.ind hT y‖ := by
  have e1 : N29_7.Green.ind hS y = N29_7.Green.ind hS (N29_7.Green.ind hT y) := by
    refine Lp.ext ?_
    filter_upwards [N29_7.Green.coeFn_ind hS y,
      N29_7.Green.coeFn_ind hS (N29_7.Green.ind hT y), N29_7.Green.coeFn_ind hT y] with q h1 h2 h3
    rw [h1, h2]
    by_cases hq : q ∈ S ×ˢ (univ : Set (Fin 2))
    · have hq' : q ∈ T ×ˢ (univ : Set (Fin 2)) := ⟨hST hq.1, mem_univ _⟩
      rw [indicator_of_mem hq, indicator_of_mem hq, h3, indicator_of_mem hq']
    · rw [indicator_of_notMem hq, indicator_of_notMem hq]
  rw [e1]
  exact N29_7.Green.norm_ind_le hS _

/-- One cut at infinity, for a function whose zeros meet the circles of radii `R` to `2 R`. -/
theorem far_cut (y : GradSpace univ) {M : ℝ} (hM : ∀ t, |deriv N4_5P.cut t| ≤ M) {ε R C : ℝ}
    (hε : 0 < ε) (hR0 : 0 < R) (hC : C = 2 + 8 * π ^ 2 * (2 * M) ^ 2)
    (htail : ∀ hS : MeasurableSet {z : ℂ | R ≤ ‖z‖}, ‖N29_7.Green.ind hS y‖ ≤ ε) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace univ) (hz : ∀ r ∈ Icc R (2 * R), ∃ z, ‖z - 0‖ = r ∧ f z = 0) :
    ‖gradFeat univ (f * fun z => 1 - N4_5P.bump 0 (2 * R) z)‖ ≤ √C * ‖gradFeat univ f‖ ∧
      |⟪y, gradFeat univ (f * fun z => 1 - N4_5P.bump 0 (2 * R) z)⟫| ≤
        ε * (√C * (‖gradFeat univ f - y‖ + ε)) := by
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hb0 : (0 : ℝ) < 2 * R := by positivity
  have hS : MeasurableSet {z : ℂ | R ≤ ‖z‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  obtain ⟨w, hwdef⟩ : ∃ w : ℂ → ℝ, w = fun z => 1 - N4_5P.bump 0 (2 * R) z := ⟨_, rfl⟩
  have hwz : ∀ z, w z = 1 - N4_5P.bump 0 (2 * R) z := fun z => by rw [hwdef]
  have hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w := by
    rw [hwdef]; exact contDiff_const.sub (N4_5P.contDiff_bump 0 _)
  have hwd : ∀ z, fderiv ℝ w z = -fderiv ℝ (N4_5P.bump 0 (2 * R)) z := fun z => by
    rw [hwdef]; exact fderiv_const_sub 1
  have hw0 : ∀ z : ℂ, ‖z‖ < R → w z = 0 := fun z h => by
    have h1 : ‖z - 0‖ ≤ 2 * R / 2 := by rw [sub_zero]; linarith
    rw [hwz, N4_5P.bump_of_le hb0 h1, sub_self]
  rw [← hwdef]
  have hfw : f * w ∈ zeroSpace univ := N4_5Q.mem_zeroSpace_mul hf hw
  have hfd : ∀ z, z ∉ {z : ℂ | R ≤ ‖z‖} → fderiv ℝ (f * w) z = 0 := by
    intro z hzS
    have hlt : ‖z‖ < R := not_le.1 hzS
    refine N4_5Q.fderiv_mul_eq_zero ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with a ha
    exact hw0 a ha
  have q1 : ∀ z, |w z| ≤ 1 := fun z => by
    have h1 := N4_5P.bump_nonneg 0 (2 * R) z
    have h2 := N4_5P.bump_le_one 0 (2 * R) z
    rw [hwz, abs_le]
    constructor <;> linarith
  have q2 : ∀ z, w z ≠ 0 → z ∈ {z : ℂ | R ≤ ‖z‖} := fun z h => by
    by_contra hc
    exact h (hw0 z (not_le.1 hc))
  have q3 : ∀ z, ‖fderiv ℝ w z‖ ≤ M / R := fun z => by
    rw [hwd, norm_neg]
    refine (N4_5P.norm_fderiv_bump_le hb0 hM z).trans (le_of_eq ?_)
    rw [div_eq_div_iff hb0.ne' hR0.ne']
    ring
  have q4 : ∀ z, fderiv ℝ w z ≠ 0 → z ∈ N4_5P.ann 0 R (2 * R) := fun z h => by
    rw [hwd, neg_ne_zero] at h
    have h2 := mt (N4_5P.fderiv_bump_eq_zero (p := 0) (z := z) hb0) h
    rw [not_or, not_lt, not_lt] at h2
    exact ⟨by linarith [h2.1], h2.2⟩
  have q5 : N4_5P.ann 0 R (2 * R) ⊆ {z : ℂ | R ≤ ‖z‖} := fun z h => by
    have h1 := h.1
    rw [sub_zero] at h1
    exact h1
  have hL := N4_5P.lintegral_energy_mul (smooth1 hf) (hw.of_le (by simp)) hS hR0 q1 q2 q3 q4 q5 hz
  have e3 : 2 + 8 * π ^ 2 * (M / R) ^ 2 * (2 * R) ^ 2 = C := by
    have e4 : M / R * R = M := div_mul_cancel₀ M hR0.ne'
    calc 2 + 8 * π ^ 2 * (M / R) ^ 2 * (2 * R) ^ 2 = 2 + 8 * π ^ 2 * (2 * (M / R * R)) ^ 2 := by
          ring
      _ = C := by rw [e4, hC]
  have i2 : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) {z : ℂ | R ≤ ‖z‖} :=
    ((N24_4.ground_space univ).energy f hf).mono_set (subset_univ _)
  rw [e3, ← ofReal_integral_eq_lintegral_ofReal (energy_int hfw) (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul hC0, ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC0 (setIntegral_nonneg hS fun _ _ => sq_nonneg _))] at hL
  have h2 : ‖gradFeat univ (f * w)‖ ^ 2 ≤ C * ‖N29_7.Green.ind hS (gradFeat univ f)‖ ^ 2 := by
    rw [N29_7.Green.norm_plane_sq hfw, N29_7.Green.norm_ind_gradFeat_sq hS hf, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  have hbd : ‖gradFeat univ (f * w)‖ ≤ √C * ‖N29_7.Green.ind hS (gradFeat univ f)‖ := by
    refine le_of_sq_le_sq (h2.trans_eq ?_) (by positivity)
    rw [mul_pow, Real.sq_sqrt hC0]
  refine ⟨hbd.trans (mul_le_mul_of_nonneg_left (N29_7.Green.norm_ind_le hS _)
    (Real.sqrt_nonneg _)), ?_⟩
  have hind : ‖N29_7.Green.ind hS (gradFeat univ f)‖ ≤ ‖gradFeat univ f - y‖ + ε := by
    have e4 : gradFeat univ f = y + (gradFeat univ f - y) := by abel
    have h3 := N29_7.Green.ind_add hS y (gradFeat univ f - y)
    rw [← e4] at h3
    rw [h3]
    have h4 := norm_add_le (N29_7.Green.ind hS y) (N29_7.Green.ind hS (gradFeat univ f - y))
    have h5 := N29_7.Green.norm_ind_le hS (gradFeat univ f - y)
    have h6 := htail hS
    linarith
  rw [N29_7.Green.inner_ind hS y hfw hfd]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul (htail hS) (hbd.trans (mul_le_mul_of_nonneg_left hind (Real.sqrt_nonneg _)))
    (norm_nonneg _) hε.le

/-- **The cut-off at infinity.** -/
theorem far {D : Set ℂ} {K : ℕ → Set ℂ} (hK : Continua K) (y : GradSpace univ) {M : ℝ}
    (hM : ∀ t, |deriv N4_5P.cut t| ≤ M) {ε C : ℝ} (hε : 0 < ε)
    (hC : C = 2 + 8 * π ^ 2 * (2 * M) ^ 2) :
    ∃ m : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m ∧ ∃ E : Set ℂ, Bornology.IsBounded E ∧
      E ⊆ closure (⋃ n, K n) ∧
      (∀ z ∈ closure (⋃ n, K n), z ∈ tsupport (fun z => 1 - m z) → z ∈ E) ∧
      ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ f ∈ zeroSpace (D \ K N),
        ‖gradFeat univ (f * m)‖ ≤ √C * ‖gradFeat univ f‖ ∧
          |⟪y, gradFeat univ (f * m)⟫| ≤ ε * (√C * (‖gradFeat univ f - y‖ + ε)) := by
  by_cases hbd : Bornology.IsBounded (closure (⋃ n, K n))
  · refine ⟨fun _ => 0, contDiff_const, closure (⋃ n, K n), hbd, subset_rfl, fun z hz _ => hz, 0,
      fun N _ f _ => ?_⟩
    have e : (f * fun _ => (0 : ℝ)) = 0 := by
      funext z; simp only [Pi.mul_apply, mul_zero, Pi.zero_apply]
    rw [e, gradFeat_zero (N24_4.ground_space (univ : Set ℂ)), norm_zero, inner_zero_right, abs_zero]
    exact ⟨by positivity, by positivity⟩
  obtain ⟨q₀, hq0, _⟩ := hK.2.2
  obtain ⟨m₀, hm₀⟩ := N29_7.Green.tail_small y hε
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = m₀ + ‖q₀‖ + 1 := ⟨_, rfl⟩
  have hm00 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  have hq00 := norm_nonneg q₀
  have hR0 : 0 < R := by rw [hR]; positivity
  have htail : ∀ hS : MeasurableSet {z : ℂ | R ≤ ‖z‖}, ‖N29_7.Green.ind hS y‖ ≤ ε := fun hS => by
    have hm' : MeasurableSet {z : ℂ | (m₀ : ℝ) ≤ ‖z‖} :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    refine (norm_ind_mono hS hm' (fun z hz => ?_) y).trans (hm₀ hm')
    have h1 : R ≤ ‖z‖ := hz
    show (m₀ : ℝ) ≤ ‖z‖
    linarith
  obtain ⟨N₁, z₁, hz₁, hz₁R⟩ : ∃ N₁ : ℕ, ∃ z₁ ∈ K N₁, 2 * R < ‖z₁‖ := by
    by_contra hno
    have hno' : ∀ n, ∀ z ∈ K n, ‖z‖ ≤ 2 * R := fun n z hz => by
      by_contra hc
      exact hno ⟨n, z, hz, not_le.1 hc⟩
    have h1 : (⋃ n, K n) ⊆ Metric.closedBall (0 : ℂ) (2 * R) :=
      iUnion_subset fun n z hz => mem_closedBall_zero_iff.2 (hno' n z hz)
    exact hbd (Metric.isBounded_closedBall.subset (closure_minimal h1 Metric.isClosed_closedBall))
  refine ⟨fun z => 1 - N4_5P.bump 0 (2 * R) z,
    contDiff_const.sub (N4_5P.contDiff_bump 0 _), closure (⋃ n, K n) ∩ Metric.closedBall 0 (2 * R),
    Metric.isBounded_closedBall.subset inter_subset_right, inter_subset_left, ?_, N₁, ?_⟩
  · intro z hz hzs
    have e2 : (fun z => 1 - (1 - N4_5P.bump 0 (2 * R) z)) = N4_5P.bump 0 (2 * R) := by
      funext a; ring
    have h3 : z ∈ tsupport (N4_5P.bump 0 (2 * R)) := by
      rw [← e2]; exact hzs
    have h4 : tsupport (N4_5P.bump 0 (2 * R)) ⊆ Metric.closedBall 0 (2 * R) := by
      refine closure_minimal (fun a ha => ?_) Metric.isClosed_closedBall
      rw [mem_closedBall_zero_iff]
      by_contra hc
      have h5 : 2 * R ≤ ‖a - 0‖ := by rw [sub_zero]; exact (not_le.1 hc).le
      exact ha (N4_5P.bump_of_ge (by positivity) h5)
    exact ⟨hz, h4 h3⟩
  · intro N hN f hf
    have hfu : f ∈ zeroSpace univ := ⟨hf.1, hf.2.1, subset_univ _⟩
    refine far_cut y hM hε hR0 hC htail hfu fun r hr => ?_
    have h1 : ‖q₀ - 0‖ ≤ r := by rw [sub_zero]; linarith [hr.1]
    have h2 : r ≤ ‖z₁ - 0‖ := by rw [sub_zero]; linarith [hr.2]
    obtain ⟨z, hz, hzr⟩ := meets (hK.1 N).2.isPreconnected (hK.2.1 (Nat.zero_le N) hq0)
      (hK.2.1 hN hz₁) h1 h2
    exact ⟨z, hzr, image_eq_zero_of_notMem_tsupport fun hc => (hf.2.2 hc).2 hz⟩

/-! ### The synthesis theorem -/

/-- What is left of a test function after the two cuts is a test function of the limit domain. -/
theorem rest_mem {D : Set ℂ} {K : ℕ → Set ℂ} {N : ℕ} {f m : ℂ → ℝ} (hf : f ∈ zeroSpace (D \ K N))
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m) {E : Set ℂ}
    (hmE : ∀ z ∈ closure (⋃ n, K n), z ∈ tsupport (fun z => 1 - m z) → z ∈ E)
    {G : Finset ℂ} {s : ℝ} (hs : 0 < s) (hGE : ∀ e ∈ E, ∃ w ∈ G, ‖e - w‖ < 2 * s) :
    ((f * fun z => 1 - m z) * fun z => 1 - cvr G s z) ∈
      zeroSpace (D \ closure (⋃ n, K n)) := by
  have hfu : f ∈ zeroSpace univ := ⟨hf.1, hf.2.1, subset_univ _⟩
  have hu : (f * fun z => 1 - m z) ∈ zeroSpace univ :=
    N4_5Q.mem_zeroSpace_mul hfu (contDiff_const.sub hm)
  have hh : ((f * fun z => 1 - m z) * fun z => 1 - cvr G s z) ∈ zeroSpace univ :=
    N4_5Q.mem_zeroSpace_mul hu (contDiff_const.sub (contDiff_cvr G s))
  refine ⟨hh.1, hh.2.1, fun z hz => ?_⟩
  have h1 : z ∈ tsupport (f * fun z => 1 - m z) := tsupport_mul_subset_left hz
  have h2 : z ∈ tsupport f := tsupport_mul_subset_left h1
  refine ⟨(hf.2.2 h2).1, fun hzK => ?_⟩
  have h3 : z ∈ tsupport (fun z => 1 - m z) := tsupport_mul_subset_right h1
  obtain ⟨w, hwG, hwz⟩ := hGE z (hmE z hzK h3)
  have h5 : ((f * fun z => 1 - m z) * fun z => 1 - cvr G s z) =ᶠ[𝓝 z] 0 := by
    filter_upwards [Metric.ball_mem_nhds z hs] with a ha
    rw [Metric.mem_ball, dist_eq_norm] at ha
    have h6 : ‖a - w‖ ≤ 6 * s / 2 := by
      have h7 := tri a z w
      linarith
    have h8 : prd G (6 * s) a = 0 := prd_eq_zero (by positivity) hwG h6
    show (f a * (1 - m a)) * (1 - (1 - prd G (6 * s) a)) = 0
    rw [h8]; ring
  exact (notMem_tsupport_iff_eventuallyEq.2 h5) hz

theorem synth_main {D : Set ℂ} {K : ℕ → Set ℂ} (hK : Continua K) {x : GradSpace univ}
    (hx : ∀ n, x ∈ gradClosure univ (zeroSpace (D \ K n))) :
    x ∈ gradClosure univ (zeroSpace (D \ closure (⋃ n, K n))) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Submodule ℝ (GradSpace univ),
    Q = gradClosure univ (zeroSpace (D \ closure (⋃ n, K n))) := ⟨_, rfl⟩
  have hQc : IsClosed (Q : Set (GradSpace univ)) := by
    rw [hQ]; exact Submodule.isClosed_topologicalClosure _
  have : CompleteSpace Q := hQc.completeSpace_coe
  obtain ⟨y, hy⟩ : ∃ y : GradSpace univ, y = x - Q.starProjection x := ⟨_, rfl⟩
  have hyQ : ∀ v ∈ Q, ⟪y, v⟫ = 0 := fun v hv => by
    rw [hy]; exact Submodule.starProjection_inner_eq_zero x v hv
  have hsub (n : ℕ) : D \ closure (⋃ n, K n) ⊆ D \ K n := fun z hz =>
    ⟨hz.1, fun h => hz.2 (subset_closure (mem_iUnion.2 ⟨n, h⟩))⟩
  have hPx : Q.starProjection x ∈ Q := Submodule.starProjection_apply_mem Q x
  have hPx' : Q.starProjection x ∈ gradClosure univ (zeroSpace (D \ closure (⋃ n, K n))) := by
    rw [← hQ]; exact hPx
  have hyn (n : ℕ) : y ∈ gradClosure univ (zeroSpace (D \ K n)) := by
    rw [hy]
    exact sub_mem (hx n) (N24_4.ground_mono (hsub n) hPx')
  obtain ⟨q₀, hq0, q₁, hq1, hne⟩ := hK.2.2
  obtain ⟨M, hM0, hM⟩ := N4_5P.exists_bound_deriv_cut
  obtain ⟨C₁, hC₁⟩ : ∃ c : ℝ, c = 2 + 8 * π ^ 2 * (2 * M) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ c : ℝ, c = 1296 * π ^ 2 * 3721 := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ c : ℝ, c = 2 + 2 * (3721 * (M / 3)) ^ 2 * C₂ := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hC₃0 : 0 ≤ C₃ := by rw [hC₃]; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ c : ℝ, c = (1 + √C₁) * (‖y‖ + 1) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ‖y‖ ^ 2 ≤ ε * (‖y‖ + 2 * √C₁ + √C₃ * Λ + 1) := by
    intro ε hε hε1
    obtain ⟨m, hm, E, hE, hEK, hmE, N₁, hfar⟩ := far (D := D) hK y hM hε hC₁
    obtain ⟨g₀, hg₀, hd₀⟩ : ∃ g₀ ∈ gradFeat univ '' zeroSpace (D \ K 0), dist y g₀ < ε :=
      Metric.mem_closure_iff.1 (N24_4.ground_dense (hyn 0)) ε hε
    obtain ⟨f₀, hf₀, rfl⟩ := hg₀
    obtain ⟨L, hL0, hL⟩ := ibp (f₀ := f₀) ⟨hf₀.1, hf₀.2.1, subset_univ _⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = L * (√(C₂ * (2 * π)) * Λ) := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by rw [ha]; positivity
    have hq : 0 < ‖q₁ - q₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
    obtain ⟨s, hs, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ 60 * s ≤ ‖q₁ - q₀‖ ∧ a * s ≤ ε := by
      refine ⟨min (‖q₁ - q₀‖ / 60) (ε / (a + 1)),
        lt_min (div_pos hq (by norm_num)) (div_pos hε (by positivity)), ?_, ?_⟩
      · have h1 := min_le_left (‖q₁ - q₀‖ / 60) (ε / (a + 1))
        linarith
      · have h1 := min_le_right (‖q₁ - q₀‖ / 60) (ε / (a + 1))
        have h2 := mul_le_mul_of_nonneg_left h1 ha0
        have ha1 : 0 < a + 1 := by positivity
        have h3 : a * (ε / (a + 1)) ≤ ε := by
          rw [← mul_div_assoc, div_le_iff₀ ha1]
          linarith [mul_comm a ε, mul_add ε a 1]
        exact h2.trans h3
    obtain ⟨G, N₀, hGK, hGE, hGc⟩ := net hK.2.1 hE hEK hs
    obtain ⟨N, hN0, hN1⟩ : ∃ N : ℕ, N₀ ≤ N ∧ N₁ ≤ N := ⟨max N₀ N₁, le_max_left _ _, le_max_right _ _⟩
    obtain ⟨g₁, hg₁, hd⟩ : ∃ g₁ ∈ gradFeat univ '' zeroSpace (D \ K N), dist y g₁ < ε :=
      Metric.mem_closure_iff.1 (N24_4.ground_dense (hyn N)) ε hε
    obtain ⟨f, hf, rfl⟩ := hg₁
    have hfu : f ∈ zeroSpace univ := ⟨hf.1, hf.2.1, subset_univ _⟩
    obtain ⟨hf1, hf2⟩ := hfar N hN1 f hf
    have hrest := rest_mem hf hm hmE hs hGE
    obtain ⟨u, hudef⟩ : ∃ u : ℂ → ℝ, u = f * fun z => 1 - m z := ⟨_, rfl⟩
    rw [← hudef] at hrest
    have hu : u ∈ zeroSpace univ := by
      rw [hudef]; exact N4_5Q.mem_zeroSpace_mul hfu (contDiff_const.sub hm)
    have hu0 : ∀ z ∈ K N, u z = 0 := fun z hz => by
      have h1 : f z = 0 := image_eq_zero_of_notMem_tsupport fun hc => (hf.2.2 hc).2 hz
      rw [hudef]
      show f z * (1 - m z) = 0
      rw [h1, zero_mul]
    have hg : u * cvr G s ∈ zeroSpace univ := N4_5Q.mem_zeroSpace_mul hu (contDiff_cvr G s)
    have s1 : gradFeat univ f = gradFeat univ u + gradFeat univ (f * m) := by
      rw [hudef]; exact cut_split hfu hm
    have s2 : gradFeat univ u = gradFeat univ (u * fun z => 1 - cvr G s z) +
        gradFeat univ (u * cvr G s) := cut_split hu (contDiff_cvr G s)
    have hmQ : gradFeat univ (u * fun z => 1 - cvr G s z) ∈ Q := by
      rw [hQ]; exact gradFeat_mem_gradClosure hrest
    have hyh : ⟪y, gradFeat univ (u * fun z => 1 - cvr G s z)⟫ = 0 := hyQ _ hmQ
    -- sizes
    have nf : ‖gradFeat univ f - y‖ ≤ ε := by rw [← dist_eq_norm, dist_comm]; exact hd.le
    have nf0 : ‖y - gradFeat univ f₀‖ ≤ ε := by rw [← dist_eq_norm]; exact hd₀.le
    have nf1 : ‖gradFeat univ f‖ ≤ ‖y‖ + 1 := by
      have h1 : ‖gradFeat univ f‖ ≤ ‖y‖ + ‖gradFeat univ f - y‖ := norm_le_insert' _ _
      linarith
    have nu : ‖gradFeat univ u‖ ≤ Λ := by
      have h1 : gradFeat univ u = gradFeat univ f - gradFeat univ (f * m) := by rw [s1]; abel
      have h2 := norm_sub_le (gradFeat univ f) (gradFeat univ (f * m))
      rw [← h1] at h2
      have h3 : (0 : ℝ) ≤ 1 + √C₁ := by positivity
      have h4 := mul_le_mul_of_nonneg_left nf1 h3
      rw [hΛ]
      linarith [add_mul 1 (√C₁) ‖gradFeat univ f‖]
    have hk := norm_fderiv_prd_bound hs hM0 hM hGc
    obtain ⟨b1, b2⟩ := cut_bounds hs hGc (hK.1 N).2.isPreconnected
      (fun w hw => hK.2.1 hN0 (hGK w hw)) (hK.2.1 (Nat.zero_le N) hq0)
      (hK.2.1 (Nat.zero_le N) hq1) hs1 hk hu hu0
    have e1 : 2 + 2 * (3721 * (M / (3 * s))) ^ 2 * (1296 * π ^ 2 * s ^ 2 * 3721) = C₃ := by
      have e2 : M / (3 * s) * s = M / 3 := by
        rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]; ring
      calc 2 + 2 * (3721 * (M / (3 * s))) ^ 2 * (1296 * π ^ 2 * s ^ 2 * 3721)
          = 2 + 2 * (3721 * (M / (3 * s) * s)) ^ 2 * (1296 * π ^ 2 * 3721) := by ring
        _ = C₃ := by rw [e2, hC₃, hC₂]
    rw [e1] at b2
    have ng : ‖gradFeat univ (u * cvr G s)‖ ≤ √C₃ * Λ :=
      (norm_le_of_energy hg hu hC₃0 b2).trans (mul_le_mul_of_nonneg_left nu (Real.sqrt_nonneg _))
    have ng2 : √(∫ z, (u * cvr G s) z ^ 2) ≤ √(C₂ * (2 * π)) * (s * Λ) := by
      have h1 : ∫ z, (u * cvr G s) z ^ 2 ≤ (C₂ * (2 * π)) * (s * ‖gradFeat univ u‖) ^ 2 := by
        refine b1.trans (le_of_eq ?_)
        rw [energy_eq hu, hC₂]; ring
      have h2 : 0 ≤ C₂ * (2 * π) := by positivity
      have h3 : 0 ≤ s * ‖gradFeat univ u‖ := by positivity
      refine (Real.sqrt_le_sqrt h1).trans ?_
      rw [Real.sqrt_mul h2, Real.sqrt_sq h3]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left nu hs.le) (Real.sqrt_nonneg _)
    -- the four terms
    have t1 : ⟪y, y - gradFeat univ f⟫ ≤ ‖y‖ * ε := by
      refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [norm_sub_rev]; exact nf
    have t2 : ⟪y, gradFeat univ (f * m)⟫ ≤ ε * (√C₁ * 2) := by
      refine (le_abs_self _).trans (hf2.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have t3 : ⟪y - gradFeat univ f₀, gradFeat univ (u * cvr G s)⟫ ≤ ε * (√C₃ * Λ) :=
      (real_inner_le_norm _ _).trans (mul_le_mul nf0 ng (norm_nonneg _) hε.le)
    have t4 : ⟪gradFeat univ f₀, gradFeat univ (u * cvr G s)⟫ ≤ ε := by
      have h1 := (le_abs_self _).trans (hL _ hg)
      have h2 := mul_le_mul_of_nonneg_left ng2 hL0
      have h3 : L * (√(C₂ * (2 * π)) * (s * Λ)) = a * s := by rw [ha]; ring
      linarith
    have t5 : ⟪y, gradFeat univ (u * cvr G s)⟫ =
        ⟪y - gradFeat univ f₀, gradFeat univ (u * cvr G s)⟫ +
          ⟪gradFeat univ f₀, gradFeat univ (u * cvr G s)⟫ := by
      rw [inner_sub_left]; ring
    have t6 : ⟪y, gradFeat univ f⟫ =
        ⟪y, gradFeat univ (u * cvr G s)⟫ + ⟪y, gradFeat univ (f * m)⟫ := by
      rw [s1, inner_add_right, s2, inner_add_right, hyh, zero_add]
    have t7 : ‖y‖ ^ 2 = ⟪y, y - gradFeat univ f⟫ + ⟪y, gradFeat univ f⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have t8 : ε * (‖y‖ + 2 * √C₁ + √C₃ * Λ + 1) =
        ‖y‖ * ε + ε * (√C₁ * 2) + ε * (√C₃ * Λ) + ε := by ring
    rw [t8, t7, t6, t5]
    linarith
  have hlim : Tendsto (fun ε : ℝ => ε * (‖y‖ + 2 * √C₁ + √C₃ * Λ + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun ε : ℝ => ε * (‖y‖ + 2 * √C₁ + √C₃ * Λ + 1) := by fun_prop
    exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖y‖ ^ 2 ≤ ε * (‖y‖ + 2 * √C₁ + √C₃ * Λ + 1) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact key ε hε.1 hε.2
  have h0y : ‖y‖ ^ 2 ≤ 0 := ge_of_tendsto hlim hev
  have hy0 : y = 0 := by
    rw [← norm_eq_zero]
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h0y (sq_nonneg _))
  rw [hy, sub_eq_zero] at hy0
  rw [← hQ, hy0]
  exact hPx

/-! ### The Green variances -/

/-- The case in which the first set contains the origin. -/
theorem green_origin {D : Set ℂ} {K : ℕ → Set ℂ} (hK : Continua K) (h0 : (0 : ℂ) ∈ K 0)
    {φ : ℂ → ℝ} (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    Tendsto (fun n => greenCov (D \ K n) φ φ) atTop
      (𝓝 (greenCov (D \ closure (⋃ n, K n)) φ φ)) := by
  have hUa : Antitone fun n => D \ K n := fun i j h z hz => ⟨hz.1, fun hc => hz.2 (hK.2.1 h hc)⟩
  have hWU (n : ℕ) : D \ closure (⋃ n, K n) ⊆ D \ K n := fun z hz =>
    ⟨hz.1, fun h => hz.2 (subset_closure (mem_iUnion.2 ⟨n, h⟩))⟩
  have hcr : ∀ V : Set ℂ, (∀ z ∈ K 0, z ∉ V) → N21_2Fin.Crossed V := by
    intro V hV
    obtain ⟨q₁, hq1, hne⟩ := hK.2.2.exists_ne 0
    refine ⟨‖q₁‖, norm_pos_iff.2 hne, fun r hr => ?_⟩
    have h1 : ‖(0 : ℂ) - 0‖ ≤ r := by rw [sub_self, norm_zero]; exact hr.1.le
    have h2 : r ≤ ‖q₁ - 0‖ := by rw [sub_zero]; exact hr.2
    obtain ⟨z, hz, hzr⟩ := meets (hK.1 0).2.isPreconnected h0 hq1 h1 h2
    rw [sub_zero] at hzr
    exact ⟨z, hzr, hV z hz⟩
  have hgr (n : ℕ) : N24_4.Grounded (D \ K n) φ :=
    N21_2Fin.grounded_all
      (hcr (D \ K n) fun z hz hc => hc.2 (hK.2.1 (Nat.zero_le n) hz)) hφ hk
  have hgW : N24_4.Grounded (D \ closure (⋃ n, K n)) φ :=
    N21_2Fin.grounded_all
      (hcr (D \ closure (⋃ n, K n)) fun z hz hc =>
        hc.2 (subset_closure (mem_iUnion.2 ⟨0, hz⟩))) hφ hk
  have lim (m : Measure ℂ) (hm : IsAdmissibleDual univ (zeroSpace (D \ K 0)) m) :
      Tendsto (fun n => rieszVec univ (zeroSpace (D \ K n)) m) atTop
        (𝓝 (rieszVec univ (zeroSpace (D \ closure (⋃ n, K n))) m)) := by
    obtain ⟨x, _, hx0⟩ := N24_4.ground_limit hUa hm
    have hx : Tendsto (fun n => rieszVec univ (zeroSpace (D \ K n)) m) atTop (𝓝 x) := hx0
    have hcl (n : ℕ) : IsClosed (gradClosure univ (zeroSpace (D \ K n)) : Set (GradSpace univ)) :=
      Submodule.isClosed_topologicalClosure _
    have hxn (n : ℕ) : x ∈ gradClosure univ (zeroSpace (D \ K n)) := by
      refine (hcl n).mem_of_tendsto hx (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      exact N24_4.ground_mono (hUa hk) rieszVec_mem
    have hxW := synth_main hK hxn
    have hc : Continuous
        (gradClosure univ (zeroSpace (D \ closure (⋃ n, K n)))).starProjection :=
      ContinuousLinearMap.continuous _
    have ht : Tendsto (fun n =>
        (gradClosure univ (zeroSpace (D \ closure (⋃ n, K n)))).starProjection
          (rieszVec univ (zeroSpace (D \ K n)) m)) atTop
        (𝓝 ((gradClosure univ (zeroSpace (D \ closure (⋃ n, K n)))).starProjection x)) :=
      (hc.tendsto x).comp hx
    have e1 : (fun n => (gradClosure univ (zeroSpace (D \ closure (⋃ n, K n)))).starProjection
        (rieszVec univ (zeroSpace (D \ K n)) m)) =
          fun _ => rieszVec univ (zeroSpace (D \ closure (⋃ n, K n))) m := by
      funext n
      have h1 := N24_4.ground_project (hWU n) (N24_4.ground_bound (hUa (Nat.zero_le n)) hm)
      exact h1
    rw [e1, (Submodule.starProjection_eq_self_iff).2 hxW] at ht
    rw [tendsto_nhds_unique tendsto_const_nhds ht]
    exact hx
  have h1 : Tendsto (fun n => N24_4.groundedVector (D \ K n) φ) atTop
      (𝓝 (N24_4.groundedVector (D \ closure (⋃ n, K n)) φ)) :=
    (lim _ (hgr 0).1).sub (lim _ (hgr 0).2)
  have h2 : Tendsto
      (fun n => ⟪N24_4.groundedVector (D \ K n) φ, N24_4.groundedVector (D \ K n) φ⟫) atTop
      (𝓝 ⟪N24_4.groundedVector (D \ closure (⋃ n, K n)) φ,
        N24_4.groundedVector (D \ closure (⋃ n, K n)) φ⟫) := h1.inner h1
  have h3 : greenCov (D \ closure (⋃ n, K n)) φ φ =
      ⟪N24_4.groundedVector (D \ closure (⋃ n, K n)) φ,
        N24_4.groundedVector (D \ closure (⋃ n, K n)) φ⟫ := N24_4.signed_pair hgW hgW
  rw [h3]
  exact h2.congr fun n => (N24_4.signed_pair (hgr n) (hgr n)).symm

theorem green_main {D : Set ℂ} {K : ℕ → Set ℂ} (hK : Continua K) {φ : ℂ → ℝ} (hφ : Continuous φ)
    (hk : HasCompactSupport φ) :
    Tendsto (fun n => greenCov (D \ K n) φ φ) atTop
      (𝓝 (greenCov (D \ closure (⋃ n, K n)) φ φ)) := by
  obtain ⟨q₀, hq0, q₁, hq1, hne⟩ := hK.2.2
  have hcs : Continuous fun z : ℂ => z - -q₀ := continuous_sub_right (-q₀)
  have z0 : (0 : ℂ) - -q₀ = q₀ := by ring
  have z1 : q₁ - q₀ - -q₀ = q₁ := by ring
  have h0 : (0 : ℂ) ∈ (fun z : ℂ => z - -q₀) ⁻¹' K 0 := by
    show (0 : ℂ) - -q₀ ∈ K 0
    rw [z0]; exact hq0
  have h1 : q₁ - q₀ ∈ (fun z : ℂ => z - -q₀) ⁻¹' K 0 := by
    show q₁ - q₀ - -q₀ ∈ K 0
    rw [z1]; exact hq1
  have hcon (n : ℕ) : IsConnected ((fun z : ℂ => z - -q₀) ⁻¹' K n) :=
    (Homeomorph.isConnected_preimage (Homeomorph.subRight (-q₀))).2 (hK.1 n).2
  have hK' : Continua fun n => (fun z : ℂ => z - -q₀) ⁻¹' K n :=
    ⟨fun n => ⟨(hK.1 n).1.preimage hcs, hcon n⟩, fun i j h => preimage_mono (hK.2.1 h),
      ⟨0, h0, q₁ - q₀, h1, fun h => hne (sub_eq_zero.1 h.symm).symm⟩⟩
  have hφ' : Continuous fun z => φ (z - -q₀) := hφ.comp hcs
  have hk' : HasCompactSupport fun z => φ (z - -q₀) :=
    hk.comp_homeomorph (Homeomorph.subRight (-q₀))
  have main : Tendsto (fun n => greenCov ((fun z : ℂ => z - -q₀) ⁻¹' D \
        (fun z : ℂ => z - -q₀) ⁻¹' K n) (fun z => φ (z - -q₀)) (fun z => φ (z - -q₀))) atTop
      (𝓝 (greenCov ((fun z : ℂ => z - -q₀) ⁻¹' D \
        closure (⋃ n, (fun z : ℂ => z - -q₀) ⁻¹' K n)) (fun z => φ (z - -q₀))
          (fun z => φ (z - -q₀)))) :=
    green_origin hK' h0 hφ' hk'
  have hcl : closure (⋃ n, (fun z : ℂ => z - -q₀) ⁻¹' K n) =
      (fun z : ℂ => z - -q₀) ⁻¹' closure (⋃ n, K n) := by
    rw [← preimage_iUnion]
    exact ((Homeomorph.subRight (-q₀)).preimage_closure (⋃ n, K n)).symm
  have t (V : Set ℂ) : greenCov ((fun z : ℂ => z - -q₀) ⁻¹' V) (fun z => φ (z - -q₀))
      (fun z => φ (z - -q₀)) = greenCov V φ φ := N21_3.zeroGFFTestCov_translate V (-q₀) hφ
  have hl : greenCov ((fun z : ℂ => z - -q₀) ⁻¹' D \
      (fun z : ℂ => z - -q₀) ⁻¹' closure (⋃ n, K n)) (fun z => φ (z - -q₀))
        (fun z => φ (z - -q₀)) = greenCov (D \ closure (⋃ n, K n)) φ φ := by
    rw [← preimage_sdiff]
    exact t (D \ closure (⋃ n, K n))
  rw [hcl, hl] at main
  refine main.congr fun n => ?_
  rw [← preimage_sdiff]
  exact t (D \ K n)

end SynthAux

/-- A vector of all the complements belongs to the complement of the closure of the union. -/
theorem synthLimit :
  ∀ (D : Set ℂ), IsOpen D → ∀ K : ℕ → Set ℂ, Continua K → ∀ x : GradSpace univ,
    (∀ n, x ∈ gradClosure univ (zeroSpace (D \ K n))) →
    x ∈ gradClosure univ (zeroSpace (D \ closure (⋃ n, K n))) :=
  fun _ _ _ hK _ hx => SynthAux.synth_main hK hx

/-- The Green variances converge. -/
theorem greenLimit :
  ∀ (D : Set ℂ), IsOpen D → ∀ K : ℕ → Set ℂ, Continua K → ∀ φ : ℂ → ℝ,
    Continuous φ → HasCompactSupport φ →
    Tendsto (fun n => greenCov (D \ K n) φ φ) atTop
      (𝓝 (greenCov (D \ closure (⋃ n, K n)) φ φ)) :=
  fun _ _ _ hK _ hφ hk => SynthAux.green_main hK hφ hk

end IGBlueprint.PrintedIV.Limit
