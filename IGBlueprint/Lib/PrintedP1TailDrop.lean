import IGBlueprint.Lib.PrintedP1TailTrunc

/-!
# How much the Green form drops when the domain loses points far away

Let `A' ⊆ ℂ` contain the part of the open set `A` inside a disc about `z`, and let `A` satisfy a
Poincaré inequality on a larger disc. Then the Green form of a ring bump about `z` in `A` exceeds
that in `A'` by at most a constant which does not depend on the size of the bump, even when `z` is
close to the boundary of `A`.

The proof multiplies test functions by a cut-off and controls the error by the mean square of the
potential on a ring. That is done by duality: a potential whose source misses the disc has a
modulus which is weakly subharmonic there, and ring bumps are compared by an explicit Newton
potential.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace QuantumZipper QuantumZipper.K3
  LQGMetric
open scoped Real ContDiff ENNReal RealInnerProductSpace

namespace IGBlueprint.PrintedIV.Tail

/-! ## Gradients -/

/-- The pairing of two gradients. -/
def gdot (f g : ℂ → ℝ) (x : ℂ) : ℝ :=
  fderiv ℝ f x 1 * fderiv ℝ g x 1 + fderiv ℝ f x Complex.I * fderiv ℝ g x Complex.I

lemma norm_sq_eq_gdot (f : ℂ → ℝ) (x : ℂ) : ‖fderiv ℝ f x‖ ^ 2 = gdot f f x := by
  rw [norm_sq_clm]; unfold gdot; ring

lemma gdot_self_nonneg (f : ℂ → ℝ) (x : ℂ) : 0 ≤ gdot f f x := by
  rw [← norm_sq_eq_gdot]; positivity

lemma continuous_dir {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    Continuous fun x => fderiv ℝ f x v :=
  (hf.continuous_fderiv smooth_ne_zero).clm_apply continuous_const

lemma compact_dir {f : ℂ → ℝ} (hf : HasCompactSupport f) (v : ℂ) :
    HasCompactSupport fun x => fderiv ℝ f x v :=
  (hf.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp)

lemma continuous_gdot {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Continuous (gdot f g) :=
  ((continuous_dir hf 1).mul (continuous_dir hg 1)).add
    ((continuous_dir hf _).mul (continuous_dir hg _))

lemma integrable_gdot {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) : Integrable (gdot f g) :=
  (continuous_gdot hf hg).integrable_of_hasCompactSupport
    (((compact_dir hfc 1).mul_right).add ((compact_dir hfc _).mul_right))

lemma norm_feat {U : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace U) :
    ‖gradFeat U f‖ ^ 2 = (2 * π)⁻¹ * ∫ x, gdot f f x := by
  have hV := isDNSpace_zeroSpace U
  rw [norm_gradFeat_sq (hV.smooth _ hf) (hV.energy _ hf)]
  unfold dirichletEnergyOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp only [norm_sq_eq_gdot]
  · intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hf.2.2 h)), norm_zero, zero_pow two_ne_zero]

lemma inner_feat {U : Set ℂ} {f g : ℂ → ℝ} (hf : f ∈ zeroSpace U) (hg : g ∈ zeroSpace U) :
    ⟪gradFeat U f, gradFeat U g⟫ = (2 * π)⁻¹ * ∫ x, gdot f g x := by
  have hV := isDNSpace_zeroSpace U
  have h1 := norm_feat (hV.add_mem f hf g hg)
  rw [gradFeat_add hV hf hg, norm_add_sq_real, norm_feat hf, norm_feat hg] at h1
  have i1 := integrable_gdot hf.1 hf.2.1 hf.1
  have i2 := integrable_gdot hf.1 hf.2.1 hg.1
  have i3 := integrable_gdot hg.1 hg.2.1 hg.1
  have e : ∫ x, gdot (f + g) (f + g) x
      = (∫ x, gdot f f x) + 2 * (∫ x, gdot f g x) + ∫ x, gdot g g x := by
    have i4 : Integrable fun x => gdot f f x + 2 * gdot f g x := i1.add (i2.const_mul 2)
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul 2), ← integral_add i4 i3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have d : fderiv ℝ (f + g) x = fderiv ℝ f x + fderiv ℝ g x :=
      fderiv_add (hf.1.differentiable smooth_ne_zero x) (hg.1.differentiable smooth_ne_zero x)
    simp only [gdot, d, add_apply]
    ring
  rw [e] at h1
  linear_combination h1 / 2

lemma exists_seq {U : Set ℂ} {u : GradSpace U} (hu : u ∈ gradClosure U (zeroSpace U)) :
    ∃ f : ℕ → ℂ → ℝ, (∀ n, f n ∈ zeroSpace U) ∧
      Tendsto (fun n => gradFeat U (f n)) atTop (𝓝 u) := by
  have h : u ∈ closure (Submodule.span ℝ (gradFeat U '' zeroSpace U) : Set (GradSpace U)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hu
  obtain ⟨w, hw, hl⟩ := mem_closure_iff_seq_limit.1 h
  choose f hf he using fun n => mem_image_of_mem_span (isDNSpace_zeroSpace U) (hw n)
  exact ⟨f, hf, by simpa only [he] using hl⟩

lemma integrable_sq_mul {a b : ℂ → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hb : Continuous b) : Integrable fun x => a x ^ 2 * b x := by
  refine ((ha.pow 2).mul hb).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hac fun x hx => ?_)
  show a x ^ 2 * b x = 0
  rw [image_eq_zero_of_notMem_tsupport hx, zero_pow two_ne_zero, zero_mul]

/-- Cauchy–Schwarz for integrals. -/
lemma integral_mul_sq_le {μ : Measure ℂ} {a b : ℂ → ℝ} (ha : Integrable (fun x => a x ^ 2) μ)
    (hb : Integrable (fun x => b x ^ 2) μ) (hab : Integrable (fun x => a x * b x) μ) :
    (∫ x, a x * b x ∂μ) ^ 2 ≤ (∫ x, a x ^ 2 ∂μ) * ∫ x, b x ^ 2 ∂μ := by
  have key : ∀ t : ℝ, 0 ≤ (∫ x, a x ^ 2 ∂μ) * (t * t) + (-2 * ∫ x, a x * b x ∂μ) * t
      + ∫ x, b x ^ 2 ∂μ := fun t => by
    have i1 : Integrable (fun x => t * t * a x ^ 2 - 2 * t * (a x * b x)) μ :=
      (ha.const_mul _).sub (hab.const_mul _)
    have e : ∫ x, (t * a x - b x) ^ 2 ∂μ = (t * t * ∫ x, a x ^ 2 ∂μ)
        - 2 * t * (∫ x, a x * b x ∂μ) + ∫ x, b x ^ 2 ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (ha.const_mul _) (hab.const_mul _), ← integral_add i1 hb]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have h0 : 0 ≤ ∫ x, (t * a x - b x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    rw [e] at h0
    linear_combination h0
  have h := discrim_le_zero key
  unfold discrim at h
  nlinarith

/-! ## Ring bumps and their Newton potential -/

/-- A smooth bump on `[1/4, 1]`. -/
def bb (τ : ℝ) : ℝ := expNegInvGlue (τ - 1 / 4) * expNegInvGlue (1 - τ)

lemma contDiff_bb : ContDiff ℝ ∞ bb :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

lemma bb_nonneg (τ : ℝ) : 0 ≤ bb τ := mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

lemma bb_low {τ : ℝ} (h : τ ≤ 1 / 4) : bb τ = 0 := by
  unfold bb; rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_mul]

lemma bb_high {τ : ℝ} (h : 1 ≤ τ) : bb τ = 0 := by
  unfold bb; rw [expNegInvGlue.zero_of_nonpos (x := 1 - τ) (by linarith), mul_zero]

/-- The mass of the bump on the plane. -/
def bN : ℝ := ∫ x : ℂ, bb (‖x‖ ^ 2)

lemma continuous_bbq (z : ℂ) (r : ℝ) : Continuous fun x : ℂ => bb (‖x - z‖ ^ 2 / r ^ 2) :=
  contDiff_bb.continuous.comp (((continuous_id.sub continuous_const).norm.pow 2).div_const _)

lemma bbq_far {z x : ℂ} {r : ℝ} (hr : 0 < r) (h : r ≤ ‖x - z‖) : bb (‖x - z‖ ^ 2 / r ^ 2) = 0 := by
  refine bb_high ?_
  rw [le_div_iff₀ (by positivity), one_mul]
  exact pow_le_pow_left₀ hr.le h 2

lemma compact_bbq (z : ℂ) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport fun x : ℂ => bb (‖x - z‖ ^ 2 / r ^ 2) :=
  HasCompactSupport.intro (isCompact_closedBall z r) fun x hx => bbq_far hr (by
    rw [mem_closedBall, dist_eq_norm] at hx; exact (not_le.1 hx).le)

lemma bN_pos : 0 < bN := by
  have c : Continuous fun x : ℂ => bb (‖x‖ ^ 2) :=
    contDiff_bb.continuous.comp (continuous_norm.pow 2)
  have s : HasCompactSupport fun x : ℂ => bb (‖x‖ ^ 2) := by
    simpa using compact_bbq 0 one_pos
  refine c.integral_pos_of_hasCompactSupport_nonneg_nonzero s (fun x => bb_nonneg _)
    (x := ((3 / 4 : ℝ) : ℂ)) ?_
  refine mul_ne_zero (expNegInvGlue.pos_of_pos ?_).ne' (expNegInvGlue.pos_of_pos ?_).ne' <;>
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)] <;> norm_num

/-- The ring bump of size `r` about `z`, of mass one. -/
def ringBump (z : ℂ) (r : ℝ) (x : ℂ) : ℝ := bb (‖x - z‖ ^ 2 / r ^ 2) / (bN * r ^ 2)

lemma ringBump_nonneg (z : ℂ) (r : ℝ) (x : ℂ) : 0 ≤ ringBump z r x :=
  div_nonneg (bb_nonneg _) (mul_nonneg bN_pos.le (sq_nonneg _))

lemma contDiff_ringBump (z : ℂ) (r : ℝ) : ContDiff ℝ ∞ (ringBump z r) :=
  (contDiff_bb.comp (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _)).div_const _

lemma ringBump_far {z x : ℂ} {r : ℝ} (hr : 0 < r) (h : r ≤ ‖x - z‖) : ringBump z r x = 0 := by
  unfold ringBump; rw [bbq_far hr h, zero_div]

lemma compact_ringBump (z : ℂ) {r : ℝ} (hr : 0 < r) : HasCompactSupport (ringBump z r) :=
  HasCompactSupport.intro (isCompact_closedBall z r) fun x hx => ringBump_far hr (by
    rw [mem_closedBall, dist_eq_norm] at hx; exact (not_le.1 hx).le)

lemma tsupport_ringBump (z : ℂ) {r : ℝ} (hr : 0 < r) : tsupport (ringBump z r) ⊆ closedBall z r := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_eq_norm]
  by_contra h
  exact hx (ringBump_far hr (not_le.1 h).le)

lemma integral_ringBump (z : ℂ) {r : ℝ} (hr : 0 < r) : ∫ x, ringBump z r x = 1 := by
  have h1 : ∫ x : ℂ, bb (‖x - z‖ ^ 2 / r ^ 2) = r ^ 2 * bN := by
    rw [integral_sub_right_eq_self (fun x : ℂ => bb (‖x‖ ^ 2 / r ^ 2)) z]
    have e : (fun x : ℂ => bb (‖x‖ ^ 2 / r ^ 2)) = fun x => bb (‖r⁻¹ • x‖ ^ 2) := by
      funext x
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      congr 1; ring
    rw [e, Measure.integral_comp_inv_smul_of_nonneg volume (fun x : ℂ => bb (‖x‖ ^ 2)) hr.le,
      Complex.finrank_real_complex, smul_eq_mul]
    rfl
  unfold ringBump
  rw [integral_div, h1, mul_comm, div_self (mul_ne_zero bN_pos.ne' (pow_ne_zero _ hr.ne'))]

/-- The mass of the bump outside a square radius. -/
def bbeta (τ : ℝ) : ℝ := (∫ s in τ..1, bb s) / bN

lemma hasDerivAt_bbeta (τ : ℝ) : HasDerivAt bbeta (-bb τ / bN) τ :=
  (intervalIntegral.integral_hasDerivAt_left (contDiff_bb.continuous.intervalIntegrable _ _)
    (contDiff_bb.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_bb.continuous.continuousAt).div_const _

lemma contDiff_bbeta : ContDiff ℝ ∞ bbeta := by
  refine contDiff_infty_iff_deriv.2 ⟨fun τ => (hasDerivAt_bbeta τ).differentiableAt, ?_⟩
  rw [show deriv bbeta = fun τ => -bb τ / bN from funext fun τ => (hasDerivAt_bbeta τ).deriv]
  exact contDiff_bb.neg.div_const _

lemma bbeta_antitone : Antitone bbeta :=
  antitone_of_hasDerivAt_nonpos hasDerivAt_bbeta fun τ =>
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (bb_nonneg τ)) bN_pos.le

lemma bbeta_low {τ : ℝ} (h : τ ≤ 1 / 4) : bbeta τ = bbeta (1 / 4) := by
  unfold bbeta
  have c : ∀ a b : ℝ, IntervalIntegrable bb volume a b :=
    fun a b => contDiff_bb.continuous.intervalIntegrable _ _
  have z : ∫ s in τ..(1 / 4), bb s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro s hs
    rw [uIcc_of_le h] at hs
    exact bb_low hs.2
  rw [← intervalIntegral.integral_add_adjacent_intervals (c τ (1 / 4)) (c (1 / 4) 1), z, zero_add]

lemma bbeta_high {τ : ℝ} (h : 1 ≤ τ) : bbeta τ = 0 := by
  unfold bbeta
  have z : ∫ s in τ..1, bb s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro s hs
    rw [uIcc_of_ge h] at hs
    exact bb_high hs.1
  rw [z, zero_div]

def lam0 (s : ℝ) : ℝ := (bbeta s - bbeta (1 / 4)) / s

lemma mul_lam0 (s : ℝ) : s * lam0 s = bbeta s - bbeta (1 / 4) := by
  rcases eq_or_ne s 0 with rfl | h
  · rw [zero_mul, bbeta_low (by norm_num : (0 : ℝ) ≤ 1 / 4), sub_self]
  · exact mul_div_cancel₀ _ h

lemma contDiff_lam0 : ContDiff ℝ ∞ lam0 := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases lt_or_ge s (1 / 4) with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    show (bbeta t - bbeta (1 / 4)) / t = 0
    rw [bbeta_low (le_of_lt ht), sub_self, zero_div]
  · exact (contDiff_bbeta.contDiffAt.sub contDiffAt_const).div contDiffAt_id
      (by show s ≠ 0; intro h0; rw [h0] at h; norm_num at h)

def Lam (s : ℝ) : ℝ := ∫ t in (0:ℝ)..s, lam0 t

lemma hasDerivAt_Lam (s : ℝ) : HasDerivAt Lam (lam0 s) s :=
  intervalIntegral.integral_hasDerivAt_right (contDiff_lam0.continuous.intervalIntegrable _ _)
    (contDiff_lam0.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_lam0.continuous.continuousAt

lemma contDiff_Lam : ContDiff ℝ ∞ Lam := by
  refine contDiff_infty_iff_deriv.2 ⟨fun s => (hasDerivAt_Lam s).differentiableAt, ?_⟩
  rw [show deriv Lam = lam0 from funext fun s => (hasDerivAt_Lam s).deriv]
  exact contDiff_lam0

lemma Lam_sub {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Lam b - Lam a = -bbeta (1 / 4) * (Real.log b - Real.log a) := by
  have c : ∀ u v : ℝ, IntervalIntegrable lam0 volume u v :=
    fun u v => contDiff_lam0.continuous.intervalIntegrable _ _
  have h0 : (0 : ℝ) ∉ uIcc a b := fun h =>
    absurd ((le_min ha hb).trans h.1) (by norm_num)
  have e : ∫ t in a..b, lam0 t = ∫ t in a..b, -bbeta (1 / 4) * t⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have t1 : 1 ≤ t := (le_min ha hb).trans ht.1
    show (bbeta t - bbeta (1 / 4)) / t = -bbeta (1 / 4) * t⁻¹
    rw [bbeta_high t1, zero_sub, div_eq_mul_inv]
  unfold Lam
  rw [intervalIntegral.integral_interval_sub_left (c 0 b) (c 0 a), e,
    intervalIntegral.integral_const_mul, integral_inv h0,
    Real.log_div (by linarith) (by linarith)]

/-- The radial profile of the Newton potential of the difference of two ring bumps. -/
def Phi (r S q : ℝ) : ℝ :=
  Lam (q / r ^ 2) - Lam (q / S ^ 2) + bbeta (1 / 4) * (Real.log (S ^ 2) - Real.log (r ^ 2))

/-- Its derivative. -/
def Phid (r S q : ℝ) : ℝ := lam0 (q / r ^ 2) / r ^ 2 - lam0 (q / S ^ 2) / S ^ 2

lemma hasDerivAt_Phi (r S q : ℝ) : HasDerivAt (Phi r S) (Phid r S q) q := by
  have h : ∀ t : ℝ, HasDerivAt (fun q => Lam (q / t ^ 2)) (lam0 (q / t ^ 2) / t ^ 2) q := fun t => by
    have h1 := (hasDerivAt_Lam (q / t ^ 2)).comp q ((hasDerivAt_id q).div_const (t ^ 2))
    rw [mul_one_div] at h1
    exact h1
  exact ((h r).sub (h S)).add_const _

lemma contDiff_Phi (r S : ℝ) : ContDiff ℝ ∞ (Phi r S) :=
  ((contDiff_Lam.comp (contDiff_id.div_const _)).sub
    (contDiff_Lam.comp (contDiff_id.div_const _))).add contDiff_const

lemma contDiff_Phid (r S : ℝ) : ContDiff ℝ ∞ (Phid r S) :=
  ((contDiff_lam0.comp (contDiff_id.div_const _)).div_const _).sub
    ((contDiff_lam0.comp (contDiff_id.div_const _)).div_const _)

lemma mul_Phid {r S : ℝ} (hr : 0 < r) (hS : 0 < S) (q : ℝ) :
    q * Phid r S q = bbeta (q / r ^ 2) - bbeta (q / S ^ 2) := by
  have h : ∀ t : ℝ, 0 < t → q * (lam0 (q / t ^ 2) / t ^ 2) = bbeta (q / t ^ 2) - bbeta (1 / 4) :=
    fun t ht => by rw [← mul_lam0 (q / t ^ 2)]; ring
  unfold Phid
  rw [mul_sub, h r hr, h S hS]; ring

lemma Phid_add {r S : ℝ} (hr : 0 < r) (hS : 0 < S) (q : ℝ) :
    Phid r S q + q * deriv (Phid r S) q
      = -bb (q / r ^ 2) / (bN * r ^ 2) + bb (q / S ^ 2) / (bN * S ^ 2) := by
  have h1 : HasDerivAt (fun q => q * Phid r S q) (1 * Phid r S q + q * deriv (Phid r S) q) q :=
    (hasDerivAt_id q).mul ((contDiff_Phid r S).differentiable smooth_ne_zero q).hasDerivAt
  have h : ∀ t : ℝ, HasDerivAt (fun q => bbeta (q / t ^ 2)) (-bb (q / t ^ 2) / bN * (1 / t ^ 2)) q :=
    fun t => by
      have h1 := (hasDerivAt_bbeta (q / t ^ 2)).comp q ((hasDerivAt_id q).div_const (t ^ 2))
      exact h1
  have h2 := (h r).sub (h S)
  rw [show (fun q => q * Phid r S q) = (fun q => bbeta (q / r ^ 2)) - fun q => bbeta (q / S ^ 2)
    from funext fun q => mul_Phid hr hS q] at h1
  have := h1.unique h2
  rw [one_mul] at this
  rw [this]; ring

lemma Phi_far {r S q : ℝ} (hr : 0 < r) (hrS : r ≤ S) (hq : S ^ 2 ≤ q) : Phi r S q = 0 := by
  have hS : 0 < S := hr.trans_le hrS
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  have hS2 : (0 : ℝ) < S ^ 2 := by positivity
  have q0 : 0 < q := hS2.trans_le hq
  have a : 1 ≤ q / S ^ 2 := by rwa [le_div_iff₀ hS2, one_mul]
  have b : 1 ≤ q / r ^ 2 := by
    rw [le_div_iff₀ hr2, one_mul]; exact (pow_le_pow_left₀ hr.le hrS 2).trans hq
  unfold Phi
  rw [Lam_sub a b, Real.log_div q0.ne' hr2.ne', Real.log_div q0.ne' hS2.ne']
  ring

lemma Phi_nonneg {r S q : ℝ} (hr : 0 < r) (hrS : r ≤ S) (hq : 0 ≤ q) : 0 ≤ Phi r S q := by
  have hS : 0 < S := hr.trans_le hrS
  rcases le_total (S ^ 2) q with h | h
  · rw [Phi_far hr hrS h]
  have anti : AntitoneOn (Phi r S) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := Phid r S) (convex_Ici 0)
      (contDiff_Phi r S).continuous.continuousOn
      (fun x _ => (hasDerivAt_Phi r S x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have x0 : (0 : ℝ) < x := hx
    have h1 : bbeta (x / r ^ 2) - bbeta (x / S ^ 2) ≤ 0 :=
      sub_nonpos.2 (bbeta_antitone (div_le_div_of_nonneg_left x0.le (by positivity)
        (pow_le_pow_left₀ hr.le hrS 2)))
    rw [← mul_Phid hr hS] at h1
    exact nonpos_of_mul_nonpos_right h1 x0
  have := anti (show q ∈ Ici (0:ℝ) from hq) (show S ^ 2 ∈ Ici (0:ℝ) from sq_nonneg S) h
  rwa [Phi_far hr hrS le_rfl] at this

/-- The Newton potential: `-Δ newt = ringBump r - ringBump S`. -/
def newt (z : ℂ) (r S : ℝ) (x : ℂ) : ℝ := Phi r S (‖x - z‖ ^ 2) / 4

lemma contDiff_newt (z : ℂ) (r S : ℝ) : ContDiff ℝ ∞ (newt z r S) :=
  ((contDiff_Phi r S).comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _

lemma newt_far {z x : ℂ} {r S : ℝ} (hr : 0 < r) (hrS : r ≤ S) (h : S ≤ ‖x - z‖) :
    newt z r S x = 0 := by
  unfold newt
  rw [Phi_far hr hrS (pow_le_pow_left₀ (hr.le.trans hrS) h 2), zero_div]

lemma newt_nonneg {z x : ℂ} {r S : ℝ} (hr : 0 < r) (hrS : r ≤ S) : 0 ≤ newt z r S x :=
  div_nonneg (Phi_nonneg hr hrS (sq_nonneg _)) (by norm_num)

lemma compact_newt (z : ℂ) {r S : ℝ} (hr : 0 < r) (hrS : r ≤ S) : HasCompactSupport (newt z r S) :=
  HasCompactSupport.intro (isCompact_closedBall z S) fun x hx => newt_far hr hrS (by
    rw [mem_closedBall, dist_eq_norm] at hx; exact (not_le.1 hx).le)

lemma hasFDerivAt_sq (z x : ℂ) : HasFDerivAt (fun x : ℂ => ‖x - z‖ ^ 2)
    (2 • (innerSL ℝ (x - z)).comp (ContinuousLinearMap.id ℝ ℂ)) x :=
  ((hasFDerivAt_id x).sub_const z).norm_sq

lemma newt_dir (z : ℂ) (r S : ℝ) (x v : ℂ) :
    fderiv ℝ (newt z r S) x v = Phid r S (‖x - z‖ ^ 2) * ⟪x - z, v⟫ / 2 := by
  have h := ((hasDerivAt_Phi r S (‖x - z‖ ^ 2)).comp_hasFDerivAt x (hasFDerivAt_sq z x))
  have h' : HasFDerivAt (newt z r S) ((4 : ℝ)⁻¹ • (Phid r S (‖x - z‖ ^ 2) •
      (2 • (innerSL ℝ (x - z)).comp (ContinuousLinearMap.id ℝ ℂ)))) x := by
    have e : newt z r S = fun y => (4 : ℝ)⁻¹ • (Phi r S ∘ fun x => ‖x - z‖ ^ 2) y := by
      funext y; simp only [newt, Function.comp_def, smul_eq_mul]; ring
    rw [e]
    exact h.const_smul ((4 : ℝ)⁻¹)
  rw [h'.fderiv]
  simp only [ContinuousLinearMap.comp_id, smul_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

lemma newt_dir_dir (z : ℂ) (r S : ℝ) (x v : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ (newt z r S) y v) x v
      = deriv (Phid r S) (‖x - z‖ ^ 2) * ⟪x - z, v⟫ ^ 2 + Phid r S (‖x - z‖ ^ 2) * ⟪v, v⟫ / 2 := by
  have e : (fun y => fderiv ℝ (newt z r S) y v)
      = fun y => (2 : ℝ)⁻¹ • ((Phid r S ∘ fun x => ‖x - z‖ ^ 2) y * (innerSL ℝ v) (y - z)) := by
    funext y
    rw [newt_dir, innerSL_apply_apply, real_inner_comm, smul_eq_mul, Function.comp_apply]
    ring
  have h1 := (((contDiff_Phid r S).differentiable smooth_ne_zero
    (‖x - z‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_sq z x))
  have h2 : HasFDerivAt (fun y : ℂ => (innerSL ℝ v) (y - z))
      ((innerSL ℝ v).comp (ContinuousLinearMap.id ℝ ℂ)) x :=
    (innerSL ℝ v).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)
  have h3 : HasFDerivAt (fun y => (2 : ℝ)⁻¹ • ((Phid r S ∘ fun x => ‖x - z‖ ^ 2) y
      * (innerSL ℝ v) (y - z))) _ x := (h1.mul h2).const_smul (2 : ℝ)⁻¹
  rw [e, h3.fderiv]
  simp only [ContinuousLinearMap.comp_id, smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, Function.comp_apply]
  rw [real_inner_comm (x - z) v]
  ring

/-- **The Newton identity** for the difference of two ring bumps. -/
theorem newton {z : ℂ} {r S : ℝ} (hr : 0 < r) (hrS : r ≤ S) {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ∫ x, gdot (newt z r S) w x = ∫ x, (ringBump z r x - ringBump z S x) * w x := by
  have hS : 0 < S := hr.trans_le hrS
  have hn := contDiff_newt z r S
  have hnc := compact_newt z hr hrS
  have g : ∀ v : ℂ, ContDiff ℝ ∞ fun y => fderiv ℝ (newt z r S) y v := fun v =>
    (hn.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hgc : ∀ v : ℂ, HasCompactSupport fun y => fderiv ℝ (newt z r S) y v := fun v =>
    compact_dir hnc v
  have i1 : ∀ v : ℂ, Integrable fun x => fderiv ℝ (newt z r S) x v * fderiv ℝ w x v := fun v =>
    ((g v).continuous.mul (continuous_dir hw v)).integrable_of_hasCompactSupport (hgc v).mul_right
  have i2 : ∀ v : ℂ, Integrable fun x =>
      fderiv ℝ (fun y => fderiv ℝ (newt z r S) y v) x v * w x := fun v =>
    ((continuous_dir (g v) v).mul hw.continuous).integrable_of_hasCompactSupport
      (compact_dir (hgc v) v).mul_right
  have ibp : ∀ v : ℂ, ∫ x, fderiv ℝ (newt z r S) x v * fderiv ℝ w x v
      = -∫ x, fderiv ℝ (fun y => fderiv ℝ (newt z r S) y v) x v * w x := fun v =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v) (i2 v) (i1 v)
      (((g v).continuous.mul hw.continuous).integrable_of_hasCompactSupport (hgc v).mul_right)
      (fun x _ => (g v).differentiable smooth_ne_zero x)
      (fun x _ => hw.differentiable smooth_ne_zero x)
  unfold gdot
  rw [integral_add (i1 1) (i1 _), ibp 1, ibp Complex.I, ← neg_add, ← integral_add (i2 1) (i2 _),
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have key := Phid_add hr hS (‖x - z‖ ^ 2)
  have a1 : ⟪x - z, (1 : ℂ)⟫ = (x - z).re := by simp [Complex.inner]
  have a2 : ⟪x - z, Complex.I⟫ = (x - z).im := by
    simp [Complex.inner]
    try ring
  have a3 : ⟪(1 : ℂ), (1 : ℂ)⟫ = 1 := by simp [Complex.inner]
  have a4 : ⟪Complex.I, Complex.I⟫ = 1 := by simp [Complex.inner]
  have q : ‖x - z‖ ^ 2 = (x - z).re ^ 2 + (x - z).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  dsimp only
  rw [newt_dir_dir, newt_dir_dir, a1, a2, a3, a4]
  unfold ringBump
  linear_combination (-(w x)) * key + (w x) * deriv (Phid r S) (‖x - z‖ ^ 2) * q

/-! ## The modulus of a potential without source is weakly subharmonic -/

/-- A smooth convex function below the positive part. -/
def Hs (e t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, Real.smoothTransition (s / e)

lemma continuous_eta (e : ℝ) : Continuous fun s => Real.smoothTransition (s / e) :=
  Real.smoothTransition.continuous.comp (continuous_id.div_const _)

lemma hasDerivAt_Hs (e t : ℝ) : HasDerivAt (Hs e) (Real.smoothTransition (t / e)) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_eta e).intervalIntegrable _ _)
    ((continuous_eta e).stronglyMeasurableAtFilter _ _) (continuous_eta e).continuousAt

lemma contDiff_Hs (e : ℝ) : ContDiff ℝ ∞ (Hs e) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_Hs e t).differentiableAt, ?_⟩
  rw [show deriv (Hs e) = fun t => Real.smoothTransition (t / e) from
    funext fun t => (hasDerivAt_Hs e t).deriv]
  exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)

lemma Hs_nonpos {e t : ℝ} (he : 0 < e) (ht : t ≤ 0) : Hs e t = 0 := by
  unfold Hs
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro s hs
  rw [uIcc_of_ge ht] at hs
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs.2 he.le)

lemma Hs_bounds {e t : ℝ} (he : 0 < e) (ht : 0 ≤ t) : t - e ≤ Hs e t ∧ Hs e t ≤ t := by
  have c : ∀ a b : ℝ, IntervalIntegrable (fun s => Real.smoothTransition (s / e)) volume a b :=
    fun a b => (continuous_eta e).intervalIntegrable _ _
  have n : ∀ u : ℝ, 0 ≤ u → 0 ≤ Hs e u := fun u hu =>
    intervalIntegral.integral_nonneg hu fun s _ => Real.smoothTransition.nonneg _
  refine ⟨?_, ?_⟩
  · rcases le_total t e with h | h
    · linarith [n t ht]
    have s : Hs e t - Hs e e = t - e := by
      unfold Hs
      rw [intervalIntegral.integral_interval_sub_left (c 0 t) (c 0 e),
        intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
      · simp
      intro s hs
      rw [uIcc_of_le h] at hs
      exact Real.smoothTransition.one_of_one_le ((one_le_div he).2 hs.1)
    linarith [n e he.le]
  · have h := intervalIntegral.integral_mono_on ht (c 0 t) intervalIntegrable_const
      (g := fun _ => (1 : ℝ)) fun s _ => Real.smoothTransition.le_one _
    simpa [Hs] using h

lemma abs_le_Hs {e : ℝ} (he : 0 < e) (t : ℝ) : |t| - e ≤ Hs e t + Hs e (-t) ∧ Hs e t + Hs e (-t) ≤ |t| := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, Hs_nonpos he (neg_nonpos.2 h), add_zero]; exact Hs_bounds he h
  · rw [abs_of_nonpos h, Hs_nonpos he h, zero_add]; exact Hs_bounds he (neg_nonneg.2 h)

lemma exists_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv Real.smoothTransition t| ≤ M := by
  have c : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (c.continuousOn (s := Icc (0:ℝ) 1))
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases h : t ∈ Icc (0:ℝ) 1
  · exact (hM t h).trans (le_max_left _ _)
  have z : deriv Real.smoothTransition t = 0 := by
    rcases not_and_or.1 h with h | h
    · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with s hs
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [e.deriv_eq, deriv_const]
    · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with s hs
        exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [e.deriv_eq, deriv_const]
  rw [z, abs_zero]; exact le_max_right _ _

/-- For one function: the bump of size `r` sees no more than the bump of size `S`, up to the
failure of `h` to be a potential without source in the disc. -/
lemma sub_bump {A : Set ℂ} {z : ℂ} {r S e : ℝ} (hr : 0 < r) (hrS : r ≤ S) (he : 0 < e) :
    ∃ C1 C2 : ℝ, ∀ (v : GradSpace A),
      (∀ ψ ∈ zeroSpace A, (∀ x, S ≤ ‖x - z‖ → ψ x = 0) → ⟪v, gradFeat A ψ⟫ = 0) →
      ∀ h ∈ zeroSpace A, ∫ x, (ringBump z r x - ringBump z S x) * Hs e (h x)
        ≤ 2 * π * (‖gradFeat A h - v‖ * √(C1 + C2 * ‖gradFeat A h‖ ^ 2)) := by
  set n := newt z r S with hn
  have nd : ContDiff ℝ ∞ n := contDiff_newt z r S
  have nc : HasCompactSupport n := compact_newt z hr hrS
  obtain ⟨M, hM0, hM⟩ := exists_deriv_bound
  obtain ⟨N, hN⟩ := nc.exists_bound_of_continuous nd.continuous
  have ig : Integrable (gdot n n) := integrable_gdot nd nc nd
  set D : ℝ := N * M / e with hD
  refine ⟨(2 * π)⁻¹ * (2 * ∫ x, gdot n n x), 2 * D ^ 2, fun v hv h hh => ?_⟩
  set η : ℂ → ℝ := fun x => Real.smoothTransition (h x / e) with hη
  have ηd : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp (hh.1.div_const _)
  set ψ : ℂ → ℝ := fun x => n x * η x with hψ
  have ψd : ContDiff ℝ ∞ ψ := nd.mul ηd
  have ψs : tsupport ψ ⊆ tsupport h := by
    refine closure_mono fun x hx => ?_
    refine fun h0 => hx ?_
    show n x * Real.smoothTransition (h x / e) = 0
    rw [h0, zero_div, Real.smoothTransition.zero, mul_zero]
  have ψ0 : ψ ∈ zeroSpace A := ⟨ψd, nc.mul_right, ψs.trans hh.2.2⟩
  have ψv : ⟪v, gradFeat A ψ⟫ = 0 := hv ψ ψ0 fun x hx => by
    show n x * η x = 0
    rw [hn, newt_far hr hrS hx, zero_mul]
  have dη : ∀ x w, fderiv ℝ η x w
      = deriv Real.smoothTransition (h x / e) / e * fderiv ℝ h x w := fun x w => by
    have h1 : HasDerivAt (fun t => Real.smoothTransition (t / e))
        (deriv Real.smoothTransition (h x / e) * (1 / e)) (h x) := by
      have h0 := (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        (h x / e)).hasDerivAt).comp (h x) ((hasDerivAt_id (h x)).div_const e)
      exact h0
    have h2 := h1.comp_hasFDerivAt x (hh.1.differentiable smooth_ne_zero x).hasFDerivAt
    rw [show η = (fun t => Real.smoothTransition (t / e)) ∘ h from rfl, h2.fderiv]
    simp only [smul_apply, smul_eq_mul]
    ring
  have dψ : ∀ x w, fderiv ℝ ψ x w = n x * (deriv Real.smoothTransition (h x / e) / e)
      * fderiv ℝ h x w + η x * fderiv ℝ n x w := fun x w => by
    have h1 := (nd.differentiable smooth_ne_zero x).hasFDerivAt.mul
      (ηd.differentiable smooth_ne_zero x).hasFDerivAt
    rw [show ψ = n * η from rfl, h1.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, dη]
    ring
  set w : ℂ → ℝ := fun x => Hs e (h x) with hw
  have wd : ContDiff ℝ ∞ w := (contDiff_Hs e).comp hh.1
  have dw : ∀ x u, fderiv ℝ w x u = η x * fderiv ℝ h x u := fun x u => by
    have h2 := (hasDerivAt_Hs e (h x)).comp_hasFDerivAt x
      (hh.1.differentiable smooth_ne_zero x).hasFDerivAt
    rw [show w = Hs e ∘ h from rfl, h2.fderiv]
    simp only [smul_apply, smul_eq_mul, hη]
  have step : ∫ x, gdot n w x ≤ ∫ x, gdot h ψ x := by
    refine integral_mono (integrable_gdot nd nc wd) (integrable_gdot hh.1 hh.2.1 ψd) fun x => ?_
    have e1 : gdot h ψ x = gdot n w x
        + n x * (deriv Real.smoothTransition (h x / e) / e) * gdot h h x := by
      simp only [gdot, dψ, dw]; ring
    have p : 0 ≤ n x * (deriv Real.smoothTransition (h x / e) / e) * gdot h h x :=
      mul_nonneg (mul_nonneg (newt_nonneg hr hrS)
        (div_nonneg Real.smoothTransition.monotone.deriv_nonneg he.le)) (gdot_self_nonneg _ _)
    linarith
  have pair : ∫ x, gdot h ψ x = 2 * π * ⟪gradFeat A h - v, gradFeat A ψ⟫ := by
    rw [inner_sub_left, ψv, sub_zero, inner_feat hh ψ0, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  have nψ : ‖gradFeat A ψ‖ ^ 2
      ≤ (2 * π)⁻¹ * (2 * ∫ x, gdot n n x) + 2 * D ^ 2 * ‖gradFeat A h‖ ^ 2 := by
    have ih : Integrable (gdot h h) := integrable_gdot hh.1 hh.2.1 hh.1
    have bound : ∫ x, gdot ψ ψ x ≤ 2 * (∫ x, gdot n n x) + 2 * D ^ 2 * ∫ x, gdot h h x := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ig.const_mul _)
        (ih.const_mul _)]
      refine integral_mono (integrable_gdot ψd (nc.mul_right) ψd)
        ((ig.const_mul _).add (ih.const_mul _)) fun x => ?_
      set a : ℝ := n x * (deriv Real.smoothTransition (h x / e) / e) with ha
      have aD : a ^ 2 ≤ D ^ 2 := by
        have : |a| ≤ D := by
          rw [ha, abs_mul, abs_div, abs_of_pos he, hD, mul_div_assoc]
          exact mul_le_mul (hN x) (div_le_div_of_nonneg_right (hM _) he.le) (by positivity)
            ((norm_nonneg _).trans (hN x))
        exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
      have η1 : η x ^ 2 ≤ 1 := pow_le_one₀ (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)
      have key : ∀ w : ℂ, (fderiv ℝ ψ x w) ^ 2
          ≤ 2 * D ^ 2 * (fderiv ℝ h x w) ^ 2 + 2 * (fderiv ℝ n x w) ^ 2 := fun w => by
        rw [dψ, ← ha]
        have h1 := mul_le_mul_of_nonneg_right aD (sq_nonneg (fderiv ℝ h x w))
        have h2 := mul_le_mul_of_nonneg_right η1 (sq_nonneg (fderiv ℝ n x w))
        nlinarith [sq_nonneg (a * fderiv ℝ h x w - η x * fderiv ℝ n x w)]
      have k1 := key 1
      have k2 := key Complex.I
      simp only [gdot]
      nlinarith
    rw [norm_feat ψ0, norm_feat hh]
    have p : (0:ℝ) ≤ (2 * π)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_left bound p
    linear_combination this
  calc ∫ x, (ringBump z r x - ringBump z S x) * Hs e (h x)
      = ∫ x, gdot n w x := (newton hr hrS wd).symm
    _ ≤ ∫ x, gdot h ψ x := step
    _ = 2 * π * ⟪gradFeat A h - v, gradFeat A ψ⟫ := pair
    _ ≤ 2 * π * (‖gradFeat A h - v‖ * ‖gradFeat A ψ‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le nψ) (norm_nonneg _)) (by positivity)

/-! ## The potential of a ring bump on a ring about it -/

/-- A potential whose source misses the disc of radius `S` pairs with the bumps inside no more
than with the bump of size `S`. -/
lemma bump_le {A : Set ℂ} {z : ℂ} {r S : ℝ} (hr : 0 < r) (hrS : r ≤ S) {v : GradSpace A}
    (hv : ∀ ψ ∈ zeroSpace A, (∀ x, S ≤ ‖x - z‖ → ψ x = 0) → ⟪v, gradFeat A ψ⟫ = 0)
    {h : ℕ → ℂ → ℝ} (hh : ∀ n, h n ∈ zeroSpace A)
    (hl : Tendsto (fun n => gradFeat A (h n)) atTop (𝓝 v)) {e : ℝ} (he : 0 < e) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n,
      |∫ x, h n x * ringBump z r x| ≤ (∫ x, ringBump z S x * |h n x|) + err n + e := by
  have hS : 0 < S := hr.trans_le hrS
  obtain ⟨C1, C2, hC⟩ := sub_bump (A := A) (z := z) hr hrS he
  set b : ℕ → ℝ := fun n => 2 * π * (‖gradFeat A (h n) - v‖ * √(C1 + C2 * ‖gradFeat A (h n)‖ ^ 2))
    with hb
  set c : ℕ → ℝ := fun n => 2 * π * (‖-gradFeat A (h n) - -v‖ * √(C1 + C2 * ‖-gradFeat A (h n)‖ ^ 2))
    with hc
  have d0 : Tendsto (fun n => ‖gradFeat A (h n) - v‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hl
  have sq : Tendsto (fun n => √(C1 + C2 * ‖gradFeat A (h n)‖ ^ 2)) atTop
      (𝓝 (√(C1 + C2 * ‖v‖ ^ 2))) := ((hl.norm.pow 2).const_mul C2 |>.const_add C1).sqrt
  have hb0 : Tendsto b atTop (𝓝 0) := by
    simpa using (d0.mul sq).const_mul (2 * π)
  have hcb : c = b := by
    funext n
    simp only [hc, hb, norm_neg, neg_sub_neg]
    rw [norm_sub_rev]
  refine ⟨fun n => b n + c n, by rw [hcb]; simpa using hb0.add hb0, fun n => ?_⟩
  have hV := isDNSpace_zeroSpace A
  have neg_mem : -h n ∈ zeroSpace A := by simpa using hV.smul_mem (-1) _ (hh n)
  have neg_feat : gradFeat A (-h n) = -gradFeat A (h n) := by
    have := gradFeat_smul hV (-1) (hh n)
    simpa using this
  have p1 := hC v hv (h n) (hh n)
  have p2 := hC (-v) (fun ψ hψ h0 => by rw [inner_neg_left, hv ψ hψ h0, neg_zero]) (-h n) neg_mem
  rw [neg_feat] at p2
  change _ ≤ b n at p1
  change _ ≤ c n at p2
  have hd := (hh n).1.continuous
  have hcs := (hh n).2.1
  set W : ℂ → ℝ := fun x => Hs e (h n x) + Hs e (-h n x) with hW
  have c1 : Continuous fun x => Hs e (h n x) := (contDiff_Hs e).continuous.comp hd
  have c2 : Continuous fun x => Hs e (-h n x) := (contDiff_Hs e).continuous.comp hd.neg
  have Wc : Continuous W := c1.add c2
  have ib : ∀ t : ℝ, 0 < t → ∀ f : ℂ → ℝ, Continuous f → Integrable fun x => ringBump z t x * f x :=
    fun t ht f hf => ((contDiff_ringBump z t).continuous.mul hf).integrable_of_hasCompactSupport
      (compact_ringBump z ht).mul_right
  have id1 : ∀ g : ℂ → ℝ, Continuous g →
      Integrable fun x => (ringBump z r x - ringBump z S x) * g x := fun g hg => by
    simp only [sub_mul]; exact (ib r hr g hg).sub (ib S hS g hg)
  have both : ∫ x, (ringBump z r x - ringBump z S x) * W x ≤ b n + c n := by
    simp only [hW, mul_add]
    rw [integral_add (id1 _ c1) (id1 _ c2)]
    exact add_le_add p1 p2
  have split : ∫ x, ringBump z r x * W x ≤ (∫ x, ringBump z S x * W x) + (b n + c n) := by
    have e1 : ∫ x, (ringBump z r x - ringBump z S x) * W x
        = (∫ x, ringBump z r x * W x) - ∫ x, ringBump z S x * W x := by
      simp only [sub_mul]; exact integral_sub (ib r hr W Wc) (ib S hS W Wc)
    linarith
  have up : ∫ x, ringBump z S x * W x ≤ ∫ x, ringBump z S x * |h n x| :=
    integral_mono (ib S hS W Wc) (ib S hS _ hd.abs) fun x =>
      mul_le_mul_of_nonneg_left (abs_le_Hs he (h n x)).2 (ringBump_nonneg _ _ _)
  have low : (∫ x, ringBump z r x * |h n x|) - e ≤ ∫ x, ringBump z r x * W x := by
    have i1 : Integrable (ringBump z r) :=
      (contDiff_ringBump z r).continuous.integrable_of_hasCompactSupport (compact_ringBump z hr)
    have e1 : ∫ x, ringBump z r x * (|h n x| - e) = (∫ x, ringBump z r x * |h n x|) - e := by
      simp only [mul_sub]
      rw [integral_sub (ib r hr _ hd.abs) (i1.mul_const e), integral_mul_const,
        integral_ringBump z hr, one_mul]
    rw [← e1]
    exact integral_mono (ib r hr _ (hd.abs.sub continuous_const)) (ib r hr W Wc) fun x =>
      mul_le_mul_of_nonneg_left (abs_le_Hs he (h n x)).1 (ringBump_nonneg _ _ _)
  have first : |∫ x, h n x * ringBump z r x| ≤ ∫ x, ringBump z r x * |h n x| := by
    refine (abs_integral_le_integral_abs).trans_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))
    show |h n x * ringBump z r x| = ringBump z r x * |h n x|
    rw [abs_mul, abs_of_nonneg (ringBump_nonneg _ _ _), mul_comm]
  show _ ≤ (∫ x, ringBump z S x * |h n x|) + (b n + c n) + e
  linarith

set_option maxHeartbeats 1600000 in
/-- **The Green form of a ring bump drops by a bounded amount** when the domain only loses points
outside a disc about its centre. -/
theorem green_drop (c : ℂ) {s R P : ℝ} (hs : 0 < s) (hP0 : 0 ≤ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Opens ℂ, ZBAdmissible A →
      (∀ f ∈ zeroSpace (A : Set ℂ), ∫ x in ball c R, f x ^ 2 ≤ P * ∫ x, ‖fderiv ℝ f x‖ ^ 2) →
      ∀ z : ℂ, ball z s ⊆ ball c R → ∀ A' : Opens ℂ, ZBAdmissible A' →
      (A : Set ℂ) ∩ ball z s ⊆ A' → ∀ r : ℝ, 0 < r → r ≤ s / 4 →
      ∀ φ : TestOn A, (⇑φ : ℂ → ℝ) = ringBump z r →
      zeroGFFTestCov A φ φ ≤ zeroGFFTestCov A' φ φ + C := by
  set S : ℝ := s / 4 with hSdef
  have hS : 0 < S := by positivity
  set P' : ℝ := 2 * π * P with hP'
  have hP'0 : 0 ≤ P' := by positivity
  set IS : ℝ := ∫ x, ringBump 0 S x ^ 2 with hIS
  have IS0 : 0 ≤ IS := integral_nonneg fun _ => sq_nonneg _
  set M : ℝ := √IS * P' with hMdef
  have hM0 : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) hP'0
  set k' : ContDiffBump (0 : ℂ) := ⟨s / 2, 3 * s / 4, by positivity, by linarith⟩ with hk'
  obtain ⟨K, hK'⟩ := (k'.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((show ContDiff ℝ ∞ (fun x => k' x) from k'.contDiff).continuous_fderiv smooth_ne_zero)
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK' 0)
  refine ⟨(2 * π)⁻¹ * (K ^ 2 * M ^ 2), by positivity,
    fun A hA hP z hsub A' hA' hAA r hr hrS φ hφ => ?_⟩
  have poin : ∀ f ∈ zeroSpace (A : Set ℂ),
      ∫ x in ball c R, f x ^ 2 ≤ P' * ‖gradFeat (A : Set ℂ) f‖ ^ 2 := fun f hf => by
    refine (hP f hf).trans_eq ?_
    rw [norm_feat hf, hP']
    simp only [norm_sq_eq_gdot]
    field_simp
  set k : ContDiffBump z := ⟨s / 2, 3 * s / 4, by positivity, by linarith⟩ with hk
  set k0 : ContDiffBump z := ⟨s / 4, s / 2, by positivity, by linarith⟩ with hk0
  set k2 : ContDiffBump z := ⟨3 * s / 4, 7 * s / 8, by positivity, by linarith⟩ with hk2
  set κ : ℂ → ℝ := fun x => k x with hκ
  set χ : ℂ → ℝ := fun x => k2 x * (1 - k0 x) with hχ
  have κd : ContDiff ℝ ∞ κ := k.contDiff
  have κc : HasCompactSupport κ := k.hasCompactSupport
  have χd : ContDiff ℝ ∞ χ := k2.contDiff.mul (contDiff_const.sub k0.contDiff)
  have χ0 : ∀ x, 0 ≤ χ x := fun x => mul_nonneg k2.nonneg (sub_nonneg.2 k0.le_one)
  have χ1 : ∀ x, χ x ≤ 1 := fun x =>
    mul_le_one₀ k2.le_one (sub_nonneg.2 k0.le_one) (sub_le_self _ k0.nonneg)
  have χin : ∀ x, ‖x - z‖ ≤ S → χ x = 0 := fun x hx => by
    have : k0 x = 1 := k0.one_of_mem_closedBall (by rwa [mem_closedBall, dist_eq_norm])
    simp only [hχ, this, sub_self, mul_zero]
  have χout : ∀ x, 7 * s / 8 ≤ ‖x - z‖ → χ x = 0 := fun x hx => by
    have : k2 x = 0 := k2.zero_of_le_dist (by rwa [dist_eq_norm])
    simp only [hχ, this, zero_mul]
  have χts : tsupport χ ⊆ ball z s := by
    have : tsupport χ ⊆ closedBall z (7 * s / 8) := by
      refine closure_minimal (fun x hx => ?_) isClosed_closedBall
      rw [mem_closedBall, dist_eq_norm]
      by_contra h
      exact hx (χout x (not_le.1 h).le)
    exact this.trans (closedBall_subset_ball (by linarith))
  have trκ : κ = fun x => k' (x - z) := by
    funext x
    simp [hκ, hk, hk', ContDiffBump.toFun]
  have hK : ∀ x, ‖fderiv ℝ κ x‖ ≤ K := fun x => by
    rw [trκ, fderiv_comp_sub]; exact hK' _
  have ISz : ∫ x in ball c R, ringBump z S x ^ 2 ≤ IS := by
    have i : Integrable fun x => ringBump z S x ^ 2 :=
      (integrable_sq_mul (b := fun _ => 1) (contDiff_ringBump z S).continuous
        (compact_ringBump z hS) continuous_const).congr (Eventually.of_forall fun x => mul_one _)
    refine (setIntegral_le_integral i (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq ?_
    have e : (fun x => ringBump z S x ^ 2) = fun x => ringBump 0 S (x - z) ^ 2 := by
      funext x; simp [ringBump]
    rw [e]
    exact integral_sub_right_eq_self (fun x => ringBump 0 S x ^ 2) z
  have κgrad : ∀ x, gdot κ κ x ≤ K ^ 2 * χ x := fun x => by
    rcases lt_or_ge (‖x - z‖) (s / 2) with h1 | h1
    · have e : κ =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball z (s / 2) by rwa [mem_ball, dist_eq_norm])]
          with y hy
        exact k.one_of_mem_closedBall (ball_subset_closedBall hy)
      have d0 : fderiv ℝ κ x = 0 := by rw [e.fderiv_eq]; exact fderiv_const_apply 1
      have : gdot κ κ x = 0 := by simp [gdot, d0]
      rw [this]; exact mul_nonneg (sq_nonneg _) (χ0 x)
    rcases le_or_gt (‖x - z‖) (3 * s / 4) with h2 | h2
    · have a : k2 x = 1 := k2.one_of_mem_closedBall (by rwa [mem_closedBall, dist_eq_norm])
      have b : k0 x = 0 := k0.zero_of_le_dist (by rwa [dist_eq_norm])
      have : χ x = 1 := by simp only [hχ, a, b, sub_zero, mul_one]
      rw [this, mul_one, ← norm_sq_eq_gdot]
      exact pow_le_pow_left₀ (norm_nonneg _) (hK x) 2
    · have e : κ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds h2]
          with y hy
        have hy' : 3 * s / 4 < ‖y - z‖ := hy
        exact k.zero_of_le_dist (by rw [dist_eq_norm]; exact hy'.le)
      have d0 : fderiv ℝ κ x = 0 := by rw [e.fderiv_eq]; exact fderiv_const_apply 0
      have : gdot κ κ x = 0 := by simp [gdot, d0]
      rw [this]; exact mul_nonneg (sq_nonneg _) (χ0 x)
  have hbs : closedBall z r ⊆ ball z s := closedBall_subset_ball (by linarith)
  have φA : tsupport (ringBump z r) ⊆ (A : Set ℂ) := by
    rw [← hφ]; exact φ.tsupport_subset
  have φA' : tsupport (ringBump z r) ⊆ (A' : Set ℂ) := fun x hx =>
    hAA ⟨φA hx, hbs (tsupport_ringBump z hr hx)⟩
  have hne : (A : Set ℂ).Nonempty := by
    by_contra h
    have z0 : ringBump z r = fun _ => 0 := by
      funext x
      by_contra hx
      exact h ⟨x, φA (subset_tsupport _ hx)⟩
    have := integral_ringBump z hr
    rw [z0, integral_zero] at this
    exact zero_ne_one this
  have hne' : (A' : Set ℂ).Nonempty := by
    by_contra h
    have z0 : ringBump z r = fun _ => 0 := by
      funext x
      by_contra hx
      exact h ⟨x, φA' (subset_tsupport _ hx)⟩
    have := integral_ringBump z hr
    rw [z0, integral_zero] at this
    exact zero_ne_one this
  have hpos := exists_pos_energy_zeroSpace_m7d A.isOpen hne
  have hpos' := exists_pos_energy_zeroSpace_m7d A'.isOpen hne'
  let φ' : TestOn A' := ⟨ringBump z r, contDiff_ringBump z r, compact_ringBump z hr, φA'⟩
  have cov' : zeroGFFTestCov A' φ φ = ‖zbRiesz A' φ'‖ ^ 2 := by
    rw [hφ, ← real_inner_self_eq_norm_sq]
    exact zeroGFFTestCov_eq_inner hA' φ' φ'
  have cov : zeroGFFTestCov A φ φ = ‖zbRiesz A φ‖ ^ 2 := by
    rw [zeroGFFTestCov_eq_inner hA, real_inner_self_eq_norm_sq]
  rw [cov, cov']
  set u := zbRiesz A φ with hu
  have upair : ∀ g ∈ zeroSpace (A : Set ℂ), ⟪u, gradFeat (A : Set ℂ) g⟫ = ∫ x, g x * ringBump z r x :=
    fun g hg => by rw [hu, inner_zbRiesz_gradFeat hA hpos φ hg, hφ]
  obtain ⟨f, hf, hfl⟩ := exists_seq (zbRiesz_mem φ)
  change Tendsto (fun n => gradFeat (A : Set ℂ) (f n)) atTop (𝓝 u) at hfl
  set δ : ℕ → ℝ := fun n => ‖gradFeat (A : Set ℂ) (f n) - u‖ with hδ
  have δ0 : Tendsto δ atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hfl
  have hfc : ∀ n, Continuous (f n) := fun n => (hf n).1.continuous
  set I : ℕ → ℝ := fun n => ∫ x, χ x * f n x ^ 2 with hI
  have I0 : ∀ n, 0 ≤ I n := fun n => integral_nonneg fun x => mul_nonneg (χ0 x) (sq_nonneg _)
  -- the mean square of the approximations on the ring
  have ring : ∀ n, I n ≤ (M + √P' * δ n) ^ 2 := by
    intro n
    have gd : ContDiff ℝ ∞ (fun x => χ x * f n x) := χd.mul (hf n).1
    have gc : HasCompactSupport (fun x => χ x * f n x) := (hf n).2.1.mul_left
    have gA : tsupport (fun x => χ x * f n x) ⊆ (A : Set ℂ) :=
      (tsupport_mul_subset_right).trans (hf n).2.2
    let g : TestOn A := ⟨fun x => χ x * f n x, gd, gc, gA⟩
    have g0 : (fun x => χ x * f n x) ∈ zeroSpace (A : Set ℂ) := ⟨gd, gc, gA⟩
    set v := zbRiesz A g with hv
    have vpair : ∀ h ∈ zeroSpace (A : Set ℂ), ⟪v, gradFeat (A : Set ℂ) h⟫ = ∫ x, h x * (χ x * f n x) :=
      fun h hh => by rw [hv, inner_zbRiesz_gradFeat hA hpos g hh]; rfl
    have gsq : ∫ x, (χ x * f n x) ^ 2 ≤ I n := by
      have gcont : Continuous fun x => χ x * f n x := χd.continuous.mul (hfc n)
      have s1 : Integrable fun x => (χ x * f n x) ^ 2 :=
        (integrable_sq_mul (b := fun _ => 1) gcont gc continuous_const).congr
          (Eventually.of_forall fun x => mul_one _)
      have s2 : Integrable fun x => χ x * f n x ^ 2 :=
        (integrable_sq_mul (hfc n) (hf n).2.1 χd.continuous).congr
          (Eventually.of_forall fun x => mul_comm _ _)
      show _ ≤ ∫ x, χ x * f n x ^ 2
      refine integral_mono s1 s2 fun x => ?_
      · show (χ x * f n x) ^ 2 ≤ χ x * f n x ^ 2
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by
          rw [sq]; exact mul_le_of_le_one_left (χ0 x) (χ1 x)) (sq_nonneg _)
    set G : ℝ := √(∫ x, (χ x * f n x) ^ 2) with hG
    have G0 : 0 ≤ G := Real.sqrt_nonneg _
    have G2 : G ^ 2 = ∫ x, (χ x * f n x) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have gball : ∀ x ∉ ball c R, χ x * f n x = 0 := fun x hx => by
      have : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hsub (χts h))
      rw [this, zero_mul]
    obtain ⟨h, hh, hhl⟩ := exists_seq (zbRiesz_mem g)
    change Tendsto (fun m => gradFeat (A : Set ℂ) (h m)) atTop (𝓝 v) at hhl
    have hhc : ∀ m, Continuous (h m) := fun m => (hh m).1.continuous
    have sqi : ∀ a : ℂ → ℝ, Continuous a → Integrable (fun x => a x ^ 2) (volume.restrict (ball c R)) :=
      fun a ha => ((ha.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set
        ball_subset_closedBall
    have abi : ∀ a b : ℂ → ℝ, Continuous a → Continuous b →
        Integrable (fun x => a x * b x) (volume.restrict (ball c R)) := fun a b ha hb =>
      ((ha.mul hb).continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set
        ball_subset_closedBall
    have gin : ∫ x in ball c R, (χ x * f n x) ^ 2 = G ^ 2 := by
      rw [G2]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [gball x hx, zero_pow two_ne_zero]
    have vn : ‖v‖ ^ 2 ≤ P' * G ^ 2 := by
      have l1 : Tendsto (fun m => ∫ x, h m x * (χ x * f n x)) atTop (𝓝 (‖v‖ ^ 2)) := by
        have := (tendsto_const_nhds (x := v)).inner hhl (𝕜 := ℝ)
        rw [real_inner_self_eq_norm_sq] at this
        exact this.congr fun m => vpair _ (hh m)
      have l2 : Tendsto (fun m => P' * ‖gradFeat (A : Set ℂ) (h m)‖ ^ 2 * G ^ 2) atTop
          (𝓝 (P' * ‖v‖ ^ 2 * G ^ 2)) := ((hhl.norm.pow 2).const_mul _).mul_const _
      have le : (‖v‖ ^ 2) ^ 2 ≤ P' * ‖v‖ ^ 2 * G ^ 2 := by
        refine le_of_tendsto_of_tendsto' (l1.pow 2) l2 fun m => ?_
        have e : ∫ x, h m x * (χ x * f n x) = ∫ x in ball c R, h m x * (χ x * f n x) :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            rw [gball x hx, mul_zero]).symm
        rw [e]
        refine (integral_mul_sq_le (sqi _ (hhc m)) (sqi (fun x => χ x * f n x) (χd.continuous.mul (hfc n)))
          (abi (h m) (fun x => χ x * f n x) (hhc m) (χd.continuous.mul (hfc n)))).trans ?_
        rw [gin]
        exact mul_le_mul_of_nonneg_right (poin _ (hh m)) (sq_nonneg _)
      rcases eq_or_lt_of_le (sq_nonneg ‖v‖) with h0 | h0
      · rw [← h0]; positivity
      · refine le_of_mul_le_mul_right ?_ h0
        calc ‖v‖ ^ 2 * ‖v‖ ^ 2 = (‖v‖ ^ 2) ^ 2 := (sq _).symm
          _ ≤ P' * ‖v‖ ^ 2 * G ^ 2 := le
          _ = P' * G ^ 2 * ‖v‖ ^ 2 := by ring
    have vn' : ‖v‖ ≤ √P' * G := by
      have : ‖v‖ ^ 2 ≤ (√P' * G) ^ 2 := by rwa [mul_pow, Real.sq_sqrt hP'0]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) G0)).1 this
    have vu : |⟪v, u⟫| ≤ M * G := by
      refine le_of_forall_pos_le_add fun e he => ?_
      have hv0 : ∀ ψ ∈ zeroSpace (A : Set ℂ), (∀ x, S ≤ ‖x - z‖ → ψ x = 0) →
          ⟪v, gradFeat (A : Set ℂ) ψ⟫ = 0 := fun ψ hψ h0 => by
        rw [vpair ψ hψ]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
        show ψ x * (χ x * f n x) = 0
        rcases le_total S ‖x - z‖ with h1 | h1
        · rw [h0 x h1, zero_mul]
        · rw [χin x h1, zero_mul, mul_zero]
      obtain ⟨err, herr, hb⟩ := bump_le hr hrS hv0 hh hhl he
      have l1 : Tendsto (fun m => |∫ x, h m x * ringBump z r x|) atTop (𝓝 |⟪v, u⟫|) := by
        have := (hhl.inner (tendsto_const_nhds (x := u)) (𝕜 := ℝ)).abs
        refine this.congr fun m => ?_
        rw [real_inner_comm, upair _ (hh m)]
      have l2 : Tendsto (fun m => √IS * (√P' * ‖gradFeat (A : Set ℂ) (h m)‖) + err m + e) atTop
          (𝓝 (√IS * (√P' * ‖v‖) + 0 + e)) :=
        (((hhl.norm.const_mul _).const_mul _).add herr).add_const e
      have le : |⟪v, u⟫| ≤ √IS * (√P' * ‖v‖) + 0 + e := by
        refine le_of_tendsto_of_tendsto' l1 l2 fun m => (hb m).trans ?_
        refine add_le_add (add_le_add ?_ le_rfl) le_rfl
        have e1 : ∫ x, ringBump z S x * |h m x| = ∫ x in ball c R, ringBump z S x * |h m x| := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
          rw [ringBump_far hS, zero_mul]
          by_contra h1
          exact hx (hsub (by
            rw [mem_ball, dist_eq_norm]; linarith [not_le.1 h1]))
        rw [e1]
        have cs := integral_mul_sq_le (μ := volume.restrict (ball c R))
          (sqi (ringBump z S) (contDiff_ringBump z S).continuous) (sqi (fun x => |h m x|) (hhc m).abs)
          (abi (ringBump z S) (fun x => |h m x|) (contDiff_ringBump z S).continuous (hhc m).abs)
        simp only [sq_abs] at cs
        have le2 : (∫ x in ball c R, ringBump z S x * |h m x|) ^ 2
            ≤ (√IS * (√P' * ‖gradFeat (A : Set ℂ) (h m)‖)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt IS0, Real.sq_sqrt hP'0]
          exact cs.trans (mul_le_mul ISz (poin _ (hh m))
            (integral_nonneg fun _ => sq_nonneg _) IS0)
        exact (sq_le_sq₀ (integral_nonneg fun x => mul_nonneg (ringBump_nonneg _ _ _) (abs_nonneg _))
          (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))).1 le2
      refine le.trans ?_
      have : √IS * (√P' * ‖v‖) ≤ M * G := by
        have h1 : √P' * ‖v‖ ≤ P' * G := by
          refine (mul_le_mul_of_nonneg_left vn' (Real.sqrt_nonneg _)).trans_eq ?_
          rw [← mul_assoc, Real.mul_self_sqrt hP'0]
        refine (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans_eq ?_
        simp only [hMdef, hP']
        ring
      linarith
    have main : I n ≤ (M + √P' * δ n) * √(I n) := by
      have e1 : I n = ⟪v, gradFeat (A : Set ℂ) (f n)⟫ := by
        rw [vpair _ (hf n)]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      have e2 : ⟪v, gradFeat (A : Set ℂ) (f n)⟫
          = ⟪v, u⟫ + ⟪v, gradFeat (A : Set ℂ) (f n) - u⟫ := by
        rw [inner_sub_right]; ring
      have b2 : ⟪v, gradFeat (A : Set ℂ) (f n) - u⟫ ≤ √P' * G * δ n :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right vn' (norm_nonneg _))
      have GI : G ≤ √(I n) := Real.sqrt_le_sqrt gsq
      have c0 : 0 ≤ M + √P' * δ n :=
        add_nonneg hM0 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      calc I n = ⟪v, u⟫ + ⟪v, gradFeat (A : Set ℂ) (f n) - u⟫ := e1.trans e2
        _ ≤ M * G + √P' * G * δ n := add_le_add ((le_abs_self _).trans vu) b2
        _ = (M + √P' * δ n) * G := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left GI c0
    have c0 : 0 ≤ M + √P' * δ n :=
      add_nonneg hM0 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rcases eq_or_lt_of_le (I0 n) with h0 | h0
    · rw [← h0]; positivity
    have sp : 0 < √(I n) := Real.sqrt_pos.2 h0
    have : √(I n) ≤ M + √P' * δ n := by
      refine le_of_mul_le_mul_right ?_ sp
      rw [Real.mul_self_sqrt (I0 n)]; exact main
    calc I n = √(I n) ^ 2 := (Real.sq_sqrt (I0 n)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
  -- cut off
  set w : ℕ → ℂ → ℝ := fun n x => κ x ^ 2 * f n x with hw
  have wd : ∀ n, ContDiff ℝ ∞ (w n) := fun n => (κd.pow 2).mul (hf n).1
  have w0 : ∀ n, w n ∈ zeroSpace (A : Set ℂ) := fun n =>
    ⟨wd n, (hf n).2.1.mul_left, (tsupport_mul_subset_right).trans (hf n).2.2⟩
  have κts : tsupport κ ⊆ ball z s := by
    have : tsupport κ = closedBall z (3 * s / 4) := k.tsupport_eq
    rw [this]; exact closedBall_subset_ball (by linarith)
  set kf : ℕ → ℂ → ℝ := fun n x => κ x * f n x with hkf
  have kd : ∀ n, ContDiff ℝ ∞ (kf n) := fun n => κd.mul (hf n).1
  have kc : ∀ n, HasCompactSupport (kf n) := fun n => (hf n).2.1.mul_left
  have kA : ∀ n, kf n ∈ zeroSpace (A : Set ℂ) := fun n =>
    ⟨kd n, kc n, (tsupport_mul_subset_right).trans (hf n).2.2⟩
  have kA' : ∀ n, kf n ∈ zeroSpace (A' : Set ℂ) := fun n => ⟨kd n, kc n, fun x hx =>
    hAA ⟨(tsupport_mul_subset_right.trans (hf n).2.2) hx, κts (tsupport_mul_subset_left hx)⟩⟩
  have one : ∀ x, ringBump z r x ≠ 0 → κ x = 1 := fun x hx => by
    refine k.one_of_mem_closedBall ?_
    have := tsupport_ringBump z hr (subset_tsupport _ hx)
    exact closedBall_subset_closedBall (show r ≤ s / 2 by linarith) this
  set a : ℕ → ℝ := fun n => ∫ x, f n x * ringBump z r x with ha
  have al : Tendsto a atTop (𝓝 (‖u‖ ^ 2)) := by
    have := (tendsto_const_nhds (x := u)).inner hfl (𝕜 := ℝ)
    rw [real_inner_self_eq_norm_sq] at this
    exact this.congr fun n => upair _ (hf n)
  have ak : ∀ n, ∫ x, kf n x * ringBump z r x = a n := fun n => by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h0 : ringBump z r x = 0
    · simp only [h0, mul_zero]
    · simp only [hkf, one x h0, one_mul]
  have aw : ∀ n, ∫ x, w n x * ringBump z r x = a n := fun n => by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h0 : ringBump z r x = 0
    · simp only [h0, mul_zero]
    · simp only [hw, one x h0, one_pow, one_mul]
  set W : ℕ → ℝ := fun n => ‖gradFeat (A : Set ℂ) (w n)‖ with hWn
  -- the cut off functions stay bounded
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ n, W n ^ 2 ≤ B * ‖gradFeat (A : Set ℂ) (f n)‖ ^ 2 := by
    refine ⟨(2 * π)⁻¹ * (2 * (2 * π) + 8 * K ^ 2 * P'), fun n => ?_⟩
    have i1 : Integrable (gdot (f n) (f n)) := integrable_gdot (hf n).1 (hf n).2.1 (hf n).1
    have i2 : IntegrableOn (fun x => f n x ^ 2) (ball c R) :=
      (((hfc n).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set
        ball_subset_closedBall
    have i3 : Integrable ((ball c R).indicator fun x => f n x ^ 2) :=
      i2.integrable_indicator measurableSet_ball
    have pt : ∀ x, gdot (w n) (w n) x ≤ 2 * gdot (f n) (f n) x
        + 8 * K ^ 2 * (ball c R).indicator (fun x => f n x ^ 2) x := by
      intro x
      have dw : ∀ v : ℂ, fderiv ℝ (w n) x v
          = κ x ^ 2 * fderiv ℝ (f n) x v + 2 * κ x * f n x * fderiv ℝ κ x v := fun v => by
        have h1 := ((κd.differentiable smooth_ne_zero x).hasFDerivAt.pow 2).mul
          ((hf n).1.differentiable smooth_ne_zero x).hasFDerivAt
        rw [show w n = (fun x => κ x ^ 2) * f n from rfl, h1.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        ring
      have κ1 : κ x ^ 2 ≤ 1 := pow_le_one₀ k.nonneg k.le_one
      have κ0 : 0 ≤ κ x ^ 2 := sq_nonneg _
      have grad : gdot κ κ x * f n x ^ 2
          ≤ K ^ 2 * (ball c R).indicator (fun x => f n x ^ 2) x := by
        by_cases hx : x ∈ ball c R
        · rw [indicator_of_mem hx]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← norm_sq_eq_gdot]; exact pow_le_pow_left₀ (norm_nonneg _) (hK x) 2
        · have : gdot κ κ x = 0 := by
            have d0 : fderiv ℝ κ x = 0 :=
              fderiv_of_notMem_tsupport ℝ fun h => hx (hsub (κts h))
            simp [gdot, d0]
          rw [this, zero_mul, indicator_of_notMem hx, mul_zero]
      have key : ∀ v : ℂ, (fderiv ℝ (w n) x v) ^ 2
          ≤ 2 * (fderiv ℝ (f n) x v) ^ 2 + 8 * ((fderiv ℝ κ x v) ^ 2 * f n x ^ 2) := fun v => by
        rw [dw]
        have h1 : (κ x ^ 2) ^ 2 ≤ 1 := pow_le_one₀ κ0 κ1
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (fderiv ℝ (f n) x v))
        have h3 := mul_le_mul_of_nonneg_right κ1 (sq_nonneg (f n x * fderiv ℝ κ x v))
        nlinarith [sq_nonneg (κ x ^ 2 * fderiv ℝ (f n) x v - 2 * κ x * f n x * fderiv ℝ κ x v)]
      have k1 := key 1
      have k2 := key Complex.I
      simp only [gdot] at grad ⊢
      nlinarith
    have int : ∫ x, gdot (w n) (w n) x ≤ 2 * (∫ x, gdot (f n) (f n) x)
        + 8 * K ^ 2 * ∫ x in ball c R, f n x ^ 2 := by
      rw [← integral_indicator measurableSet_ball, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (i1.const_mul _) (i3.const_mul _)]
      exact integral_mono (integrable_gdot (wd n) (w0 n).2.1 (wd n))
        ((i1.const_mul _).add (i3.const_mul _)) pt
    have ff : ∫ x, gdot (f n) (f n) x = 2 * π * ‖gradFeat (A : Set ℂ) (f n)‖ ^ 2 := by
      rw [norm_feat (hf n), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have le : ∫ x, gdot (w n) (w n) x
        ≤ (2 * (2 * π) + 8 * K ^ 2 * P') * ‖gradFeat (A : Set ℂ) (f n)‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (poin _ (hf n)) (show (0:ℝ) ≤ 8 * K ^ 2 by positivity)
      rw [ff] at int
      linear_combination int + h1
    show ‖gradFeat (A : Set ℂ) (w n)‖ ^ 2 ≤ _
    rw [norm_feat (w0 n), mul_assoc]
    exact mul_le_mul_of_nonneg_left le (by positivity)
  set G' : ℝ := ‖zbRiesz A' φ'‖ ^ 2 with hG'
  set E : ℝ := (2 * π)⁻¹ * (K ^ 2 * M ^ 2) with hE
  have step : ∀ n, a n ^ 2 ≤ G' * (a n + δ n * √(B * ‖gradFeat (A : Set ℂ) (f n)‖ ^ 2)
      + (2 * π)⁻¹ * (K ^ 2 * (M + √P' * δ n) ^ 2)) := by
    intro n
    have cs : a n ^ 2 ≤ G' * ‖gradFeat (A' : Set ℂ) (kf n)‖ ^ 2 := by
      have e1 : a n = ⟪zbRiesz A' φ', gradFeat (A' : Set ℂ) (kf n)⟫ := by
        rw [inner_zbRiesz_gradFeat hA' hpos' φ' (kA' n), ← ak n]
        rfl
      rw [e1]; exact inner_sq_le _ _
    have nk : ‖gradFeat (A' : Set ℂ) (kf n)‖ ^ 2
        = ⟪gradFeat (A : Set ℂ) (f n), gradFeat (A : Set ℂ) (w n)⟫
          + (2 * π)⁻¹ * ∫ x, f n x ^ 2 * gdot κ κ x := by
      have i1 := integrable_gdot (hf n).1 (hf n).2.1 (wd n)
      have i2 : Integrable fun x => f n x ^ 2 * gdot κ κ x :=
        integrable_sq_mul (hfc n) (hf n).2.1 (continuous_gdot κd κd)
      rw [norm_feat (kA' n), inner_feat (hf n) (w0 n), ← mul_add, ← integral_add i1 i2]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have dk : ∀ v : ℂ, fderiv ℝ (kf n) x v
          = κ x * fderiv ℝ (f n) x v + f n x * fderiv ℝ κ x v := fun v => by
        have h1 := (κd.differentiable smooth_ne_zero x).hasFDerivAt.mul
          ((hf n).1.differentiable smooth_ne_zero x).hasFDerivAt
        rw [show kf n = κ * f n from rfl, h1.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul]
      have dw : ∀ v : ℂ, fderiv ℝ (w n) x v
          = κ x ^ 2 * fderiv ℝ (f n) x v + 2 * κ x * f n x * fderiv ℝ κ x v := fun v => by
        have h1 := ((κd.differentiable smooth_ne_zero x).hasFDerivAt.pow 2).mul
          ((hf n).1.differentiable smooth_ne_zero x).hasFDerivAt
        rw [show w n = (fun x => κ x ^ 2) * f n from rfl, h1.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        ring
      simp only [gdot, dk, dw]
      ring
    have b1 : ⟪gradFeat (A : Set ℂ) (f n), gradFeat (A : Set ℂ) (w n)⟫
        ≤ a n + δ n * √(B * ‖gradFeat (A : Set ℂ) (f n)‖ ^ 2) := by
      have e1 : ⟪gradFeat (A : Set ℂ) (f n), gradFeat (A : Set ℂ) (w n)⟫
          = ⟪u, gradFeat (A : Set ℂ) (w n)⟫
            + ⟪gradFeat (A : Set ℂ) (f n) - u, gradFeat (A : Set ℂ) (w n)⟫ := by
        rw [inner_sub_left]; ring
      rw [e1, upair _ (w0 n), aw n]
      refine add_le_add le_rfl ((real_inner_le_norm _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hB n)) (norm_nonneg _)
    have b2 : ∫ x, f n x ^ 2 * gdot κ κ x ≤ K ^ 2 * (M + √P' * δ n) ^ 2 := by
      have i2 : Integrable fun x => f n x ^ 2 * gdot κ κ x :=
        integrable_sq_mul (hfc n) (hf n).2.1 (continuous_gdot κd κd)
      have i3 : Integrable fun x => χ x * f n x ^ 2 :=
        (integrable_sq_mul (hfc n) (hf n).2.1 χd.continuous).congr
          (Eventually.of_forall fun x => mul_comm _ _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ring n) (sq_nonneg K))
      show _ ≤ K ^ 2 * ∫ x, χ x * f n x ^ 2
      rw [← integral_const_mul]
      refine integral_mono i2 (i3.const_mul _) fun x => ?_
      refine (mul_le_mul_of_nonneg_left (κgrad x) (sq_nonneg _)).trans_eq ?_
      ring
    refine cs.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [nk]
    exact add_le_add b1 (mul_le_mul_of_nonneg_left b2 (by positivity))
  have lim : (‖u‖ ^ 2) ^ 2 ≤ G' * (‖u‖ ^ 2 + E) := by
    have l1 := al.pow 2
    have l2 : Tendsto (fun n => G' * (a n + δ n * √(B * ‖gradFeat (A : Set ℂ) (f n)‖ ^ 2)
        + (2 * π)⁻¹ * (K ^ 2 * (M + √P' * δ n) ^ 2))) atTop
        (𝓝 (G' * (‖u‖ ^ 2 + 0 * √(B * ‖u‖ ^ 2)
          + (2 * π)⁻¹ * (K ^ 2 * (M + √P' * 0) ^ 2)))) :=
      ((al.add (δ0.mul ((hfl.norm.pow 2).const_mul B).sqrt)).add
        ((((δ0.const_mul _).const_add M).pow 2).const_mul _ |>.const_mul _)).const_mul _
    have := le_of_tendsto_of_tendsto' l1 l2 step
    rwa [zero_mul, add_zero, mul_zero, add_zero] at this
  have G'0 : 0 ≤ G' := sq_nonneg _
  have E0 : 0 ≤ E := by positivity
  have G0 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  rcases le_or_gt (‖u‖ ^ 2) E with h | h
  · linarith
  have : ‖u‖ ^ 2 - E ≤ G' := by
    refine le_of_mul_le_mul_right ?_ (show 0 < ‖u‖ ^ 2 + E by linarith)
    nlinarith [sq_nonneg E]
  linarith

end IGBlueprint.PrintedIV.Tail
