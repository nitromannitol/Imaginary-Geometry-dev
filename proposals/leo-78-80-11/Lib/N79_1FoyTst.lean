import IGBlueprint.Lib.N79_1FoySup
import IGBlueprint.Lib.N79_1FomTxt
import IGBlueprint.Lib.N9_5FinField

/-!
# Node 79.1, `LayerStep`: the tests on the disc

The layer `lay r w w'`, cut off at the height `1 / n` and transported by `z ↦ exp (z * I)`, gives the tests `tst`. The pairing with a function `F` which is analytic in
the ball and has the limits `I * h` on the circle tends to the difference of `h` at the two marks (`tst_edge`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ComplexConjugate ContDiff Interval Real

namespace IGBlueprint.Lib.N79_1Foy

open IGBlueprint SupercriticalConformalCovariance
open InteractingSLE.GFF (testIncl coe_testIncl)

/-- The coordinate. -/
def E (z : ℂ) : ℂ := Complex.exp (z * I)

theorem E_real (x : ℝ) : E x = cis x := rfl

theorem E_norm (z : ℂ) : ‖E z‖ = Real.exp (-z.im) := by simp [E, Complex.norm_exp]

theorem E_deriv (z : ℂ) : HasDerivAt E (E z * I) z := by
  have h := ((hasDerivAt_id z).mul_const I).cexp
  rw [one_mul] at h
  exact h

theorem E_diff : Differentiable ℂ E := fun z => (E_deriv z).differentiableAt

theorem E_cont : Continuous E := E_diff.continuous

theorem E_mem {z : ℂ} (hz : z ∈ up) : E z ∈ D := by
  rw [D, mem_ball_zero_iff, E_norm]
  have : 0 < z.im := hz
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)

theorem cis_dist (x w : ℝ) : ‖cis x - cis w‖ ≤ |x - w| := by
  have h : cis x - cis w = cis w * (Complex.exp (I * ((x - w : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, cis, cis, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have h1 : ‖cis w‖ = 1 := by rw [cis, Complex.norm_exp_ofReal_mul_I]
  rw [h, norm_mul, h1, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The half strip about `w`. -/
def strip (w : ℝ) : Window := ⟨{z | 0 < z.im ∧ |z.re - w| < π},
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt (continuous_re.sub continuous_const).abs continuous_const)⟩

theorem mem_strip {w : ℝ} {z : ℂ} : z ∈ (strip w : Set ℂ) ↔ 0 < z.im ∧ |z.re - w| < π := Iff.rfl

theorem E_inj (w : ℝ) : InjOn E (strip w) := by
  intro z hz y hy h
  replace hz := (mem_strip.1 hz).2
  replace hy := (mem_strip.1 hy).2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : z = y + n * (2 * π) := by
    have : (z - (y + n * (2 * π))) * I = 0 := by linear_combination hn
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right I_ne_zero)
  have h2 : z.re = y.re + n * (2 * π) := by
    have := congrArg Complex.re h1
    simpa using this
  have h3 := abs_lt.1 hz
  have h4 := abs_lt.1 hy
  have hp := Real.pi_pos
  have h5 : n = 0 := by
    have a : (n : ℝ) < 1 := by nlinarith
    have b : (-1 : ℝ) < n := by nlinarith
    have a' : n < 1 := by exact_mod_cast a
    have b' : -1 < n := by exact_mod_cast b
    omega
  rw [h1, h5]; simp

/-- Its image. -/
def img (w : ℝ) : Window := ⟨E '' strip w,
  (Complex.isOpenMap_exp.comp (Homeomorph.mulRight₀ I I_ne_zero).isOpenMap) _ (strip w).isOpen⟩

theorem E_bij (w : ℝ) : IsConformalBijection E (strip w) (img w) := ⟨E_diff.differentiableOn, (E_inj w).bijOn_image⟩

theorem img_le (w : ℝ) : img w ≤ dWin := by
  rintro _ ⟨z, hz, rfl⟩
  change E z ∈ (dWin : Set ℂ)
  have : (dWin : Set ℂ) = D := isOpen_ball.interior_eq
  rw [this]; exact E_mem (mem_strip.1 hz).1

/-- The two radii: the balls of radius `R` about the points between the marks lie in the ball. -/
structure Good (r R w w' ε : ℝ) : Prop where
  pos : 0 < r
  lt : r < R
  sub : ∀ x ∈ uIcc w w', ∀ z ∈ ball (x : ℂ) R, E z ∈ ball (cis w) ε ∧ |z.re - w| < π

theorem exists_good {w w' ε : ℝ} (h : |w' - w| < ε) (h2 : ε ≤ 2) : ∃ r R, Good r R w w' ε := by
  have hO : IsOpen {z : ℂ | E z ∈ ball (cis w) ε ∧ |z.re - w| < π} :=
    (isOpen_ball.preimage E_cont).inter (isOpen_lt (continuous_re.sub continuous_const).abs continuous_const)
  have hK : IsCompact ((fun x : ℝ => (x : ℂ)) '' uIcc w w') := isCompact_uIcc.image continuous_ofReal
  obtain ⟨R, hR, hs⟩ := hK.exists_thickening_subset_open hO (by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : |x - w| ≤ |w' - w| := abs_sub_left_of_mem_uIcc hx
    refine ⟨?_, ?_⟩
    · rw [E_real, mem_ball, dist_eq_norm]
      exact (cis_dist x w).trans_lt (h1.trans_lt h)
    · have := Real.pi_gt_three
      simp only [ofReal_re]; linarith)
  exact ⟨R / 2, R, by positivity, by linarith, fun x hx z hz => hs (mem_thickening_iff.2 ⟨x, ⟨x, hx, rfl⟩, hz⟩)⟩

section
variable {r R w w' ε : ℝ}

/-- The cut-off at the height `1 / n`. -/
def cutH (n : ℕ) (z : ℂ) : ℝ := Real.smoothTransition (n * z.im - 1)

theorem cutH_smooth (n : ℕ) : ContDiff ℝ ∞ (cutH n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul imCLM.contDiff).sub contDiff_const)

theorem cutH_abs (n : ℕ) (z : ℂ) : |cutH n z| ≤ 1 := by
  rw [cutH, abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _

theorem cutH_ev {z : ℂ} (hz : z ∈ up) : ∀ᶠ n : ℕ in atTop, cutH n z = 1 := by
  have h0 : 0 < z.im := hz
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * z.im) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const h0
  filter_upwards [h1.eventually_ge_atTop 2] with n hn
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem cutH_supp {n : ℕ} {z : ℂ} (h : cutH n z ≠ 0) : 1 ≤ n * z.im := by
  by_contra h'
  exact h (Real.smoothTransition.zero_of_nonpos (by linarith))

theorem Good.seg_strip (H : Good r R w w' ε) {z : ℂ} (hz : z ∈ seg r w w') : E z ∈ ball (cis w) ε ∧ |z.re - w| < π := by
  obtain ⟨x, hx, h⟩ := mem_seg.1 hz
  exact H.sub x hx z (closedBall_subset_ball H.lt h)

/-- The cut layer. -/
def lcut (r w w' c : ℝ) (n : ℕ) (z : ℂ) : ℝ := c * cutH n z * lay r w w' z

theorem lcut_supp (hr : 0 < r) (c : ℝ) (n : ℕ) : tsupport (lcut r w w' c n) ⊆ seg r w w' ∩ {z | 1 ≤ n * z.im} := by
  refine closure_minimal (fun z hz => ?_) ((seg_compact _ _ _).isClosed.inter (isClosed_le (by fun_prop) (by fun_prop)))
  have h : c * cutH n z * lay r w w' z ≠ 0 := hz
  exact ⟨not_not.1 fun h' => h (by rw [lay_zero hr h', mul_zero]), cutH_supp fun h' => h (by rw [h', mul_zero, zero_mul])⟩

theorem Good.lcut_strip (H : Good r R w w' ε) (c : ℝ) (n : ℕ) : tsupport (lcut r w w' c n) ⊆ strip w := fun z hz => by
  have h := lcut_supp H.pos c n hz
  refine mem_strip.2 ⟨?_, (H.seg_strip h.1).2⟩
  have h1 : 1 ≤ n * z.im := h.2
  have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
  by_contra h3
  nlinarith

/-- The cut layer as a test in the half strip. -/
def Good.pre (H : Good r R w w' ε) (c : ℝ) (n : ℕ) : Test (strip w) :=
  ⟨lcut r w w' c n, (contDiff_const.mul (cutH_smooth n)).mul (lay_smooth H.pos),
    (seg_compact r w w').of_isClosed_subset (isClosed_tsupport _) ((lcut_supp H.pos c n).trans inter_subset_left), H.lcut_strip c n⟩

/-- The tests on the disc. -/
def Good.tst (H : Good r R w w' ε) (c : ℝ) (n : ℕ) : DiskTest := testIncl (img w) dWin (confPushTest (E_bij w) (H.pre c n))

theorem Good.tst_coe (H : Good r R w w' ε) (c : ℝ) (n : ℕ) : (H.tst c n : ℂ → ℝ) = confPushTest (E_bij w) (H.pre c n) :=
  coe_testIncl (img_le w) _

theorem Good.tst_int (H : Good r R w w' ε) (c : ℝ) (n : ℕ) (u : ℂ → ℝ) :
    ∫ z, u z * H.tst c n z = ∫ z, u (E z) * lcut r w w' c n z := by
  rw [H.tst_coe]
  exact ZBConformal.integral_mul_confPushTest (E_bij w) (H.pre c n) u

theorem Good.tst_val (H : Good r R w w' ε) (c : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ strip w) :
    H.tst c n (E z) = Real.exp (z.im) ^ 2 * lcut r w w' c n z := by
  have h := N9_5Fin.confPush_val (E_bij w) (H.pre c n) (z := z) hz
  rw [← H.tst_coe, (E_deriv z).deriv, norm_mul, norm_I, mul_one, E_norm] at h
  have h1 : Real.exp z.im * Real.exp (-z.im) = 1 := by rw [← Real.exp_add]; simp
  change _ = lcut r w w' c n z at h
  rw [← h]
  linear_combination (-(H.tst c n (E z)) * (Real.exp z.im * Real.exp (-z.im) + 1)) * h1

theorem Good.tst_out (H : Good r R w w' ε) (c : ℝ) (n : ℕ) {z : ℂ} (hz : z ∉ E '' strip w) : H.tst c n z = 0 := by
  rw [H.tst_coe]
  exact image_eq_zero_of_notMem_tsupport fun h => hz ((confPushTest (E_bij w) (H.pre c n)).tsupport_subset h)

theorem Good.tst_supp (H : Good r R w w' ε) (c : ℝ) (n : ℕ) : tsupport (H.tst c n) ⊆ ball (cis w) ε := by
  have h1 : tsupport (H.tst c n) ⊆ E '' tsupport (lcut r w w' c n) := by
    refine closure_minimal (fun z hz => ?_) (((seg_compact r w w').of_isClosed_subset (isClosed_tsupport _)
      ((lcut_supp H.pos c n).trans inter_subset_left)).image E_cont).isClosed
    have h2 : z ∈ E '' strip w := not_not.1 fun h => hz (H.tst_out c n h)
    obtain ⟨y, hy, rfl⟩ := h2
    refine ⟨y, subset_tsupport _ fun h => hz ?_, rfl⟩
    rw [H.tst_val c n hy, h, mul_zero]
  refine h1.trans ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (H.seg_strip (lcut_supp H.pos c n hy).1).1

/-- **The pairing with an analytic function.** -/
theorem Good.tst_edge (H : Good r R w w' ε) (c : ℝ) (F : ℂ → ℂ) (h : ℝ → ℝ) (hF : DifferentiableOn ℂ F (ball (cis w) ε ∩ D))
    (hl : ∀ x : ℝ, cis x ∈ ball (cis w) ε → Tendsto F (𝓝[D] (cis x)) (𝓝 (I * h x))) :
    Tendsto (fun n => ∫ z, (F z).re * H.tst c n z) atTop (𝓝 (c * ((h w' - h w) * mass r / 2))) := by
  have hB : Bdry (fun z => F (E z)) h w w' R := by
    refine ⟨fun x hx => hF.comp E_diff.differentiableOn fun z hz => ⟨(H.sub x hx z hz.1).1, E_mem hz.2⟩, fun x hx s hs => ?_⟩
    have hs' : (s : ℂ) ∈ ball (x : ℂ) R := by rw [mem_ball, dist_eq, ← ofReal_sub, norm_real]; exact hs
    have h1 := hl s (H.sub x hx s hs').1
    refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (E_cont.tendsto (s : ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using E_mem hz
  obtain ⟨hi, he⟩ := pair_sup H.pos H.lt hB
  have h1 : ∀ n, ∫ z, (F z).re * H.tst c n z = ∫ z in up, c * cutH n z * ((F (E z)).re * lay r w w' z) := fun n => by
    rw [H.tst_int, ← integral_indicator isOpen_up.measurableSet]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ up
    · simp only [indicator_of_mem hz, lcut]; ring
    · have : lcut r w w' c n z = 0 := image_eq_zero_of_notMem_tsupport fun h' => hz (mem_strip.1 (H.lcut_strip c n h')).1
      simp only [indicator_of_notMem hz, this, mul_zero]
  simp_rw [h1]
  rw [← he, ← integral_const_mul]
  refine tendsto_integral_of_dominated_convergence (fun z => |c| * ‖(F (E z)).re * lay r w w' z‖) (fun n => ?_) (hi.norm.const_mul _)
    (fun n => .of_forall fun z => ?_) ?_
  · exact (continuous_const.mul (cutH_smooth n).continuous).aestronglyMeasurable.mul hi.aestronglyMeasurable
  · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (cutH_abs n z)) (norm_nonneg _)
  · refine (ae_restrict_iff' isOpen_up.measurableSet).2 (.of_forall fun z hz => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [cutH_ev hz] with n hn
    rw [hn, mul_one]

end

end IGBlueprint.Lib.N79_1Foy
