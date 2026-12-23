import IGBlueprint.Lib.N40_2RepChart
import LQGMetric.Field.ExistGFF

/-!
# Node 40.2, repaired form: fields with a continuous antiderivative fill the centre

If near the centre the field is `∂_re ∂_im F` with a continuous `F`, plus a continuous function, then the cutoffs at the
centre converge to it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib
open LQGMetric (TestC DistC)
open LQGMetric.GFFExist (d12 dIm antiDist testC_bounded)

theorem fillCut_smooth (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => fillCut ((2:ℂ)^n*z) :=
  fillCut_spec.1.comp (contDiff_const.mul contDiff_id)

theorem fillCut_zero {n : ℕ} {z : ℂ} (hz : ‖z‖ < ((2:ℝ)^n)⁻¹) : fillCut ((2:ℂ)^n*z) = 0 := by
  refine fillCut_spec.2.1 ?_
  rw [mem_ball_zero_iff, norm_mul, norm_pow, Complex.norm_two]
  calc (2:ℝ)^n * ‖z‖ < 2^n * ((2:ℝ)^n)⁻¹ := mul_lt_mul_of_pos_left hz (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

theorem fillCut_one {n : ℕ} {z : ℂ} (hz : 2 * ((2:ℝ)^n)⁻¹ ≤ ‖z‖) : fillCut ((2:ℂ)^n*z) = 1 := by
  refine fillCut_spec.2.2.1 ?_
  rw [mem_compl_iff, mem_ball_zero_iff, norm_mul, norm_pow, Complex.norm_two, not_lt]
  calc (2:ℝ) = 2^n * (2 * ((2:ℝ)^n)⁻¹) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)

theorem tsupport_mul_sub (φ : DiskTest) (f : ℂ → ℝ) : tsupport (fun z => φ z * f z) ⊆ tsupport φ :=
  closure_mono fun z hz => by
    rw [Function.mem_support] at hz ⊢
    exact fun h => hz (by rw [h, zero_mul])

/-- The test function cut at the centre. -/
def cutT (φ : DiskTest) (n : ℕ) : DiskTest :=
  ⟨fun z => φ z * fillCut ((2:ℂ)^n*z), φ.contDiff.mul (fillCut_smooth n),
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_sub _ _),
    (tsupport_mul_sub _ _).trans φ.tsupport_subset⟩

/-- The part of the test function at the centre. -/
def capT (φ : DiskTest) (n : ℕ) : DiskTest := φ - cutT φ n

theorem capT_apply (φ : DiskTest) (n : ℕ) (z : ℂ) : capT φ n z = φ z * (1 - fillCut ((2:ℂ)^n*z)) := by
  show φ z - φ z * fillCut ((2:ℂ)^n*z) = _
  ring

theorem capT_zero (φ : DiskTest) {n : ℕ} {z : ℂ} (hz : 2 * ((2:ℝ)^n)⁻¹ ≤ ‖z‖) : capT φ n z = 0 := by
  rw [capT_apply, fillCut_one hz]; ring

theorem tsupport_capT (φ : DiskTest) (n : ℕ) : tsupport (capT φ n) ⊆ closedBall 0 (2 * ((2:ℝ)^n)⁻¹) := by
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hz (capT_zero φ (not_le.1 h).le)

theorem restrict_cut (g : DiskField) (φ : DiskTest) (n : ℕ) :
    restrictField punctured g (asTest punctured fun z => φ z * fillCut ((2:ℂ)^n*z)) = g (cutT φ n) := by
  have hsupp : tsupport (cutT φ n) ⊆ points punctured := by
    rw [PlaneTurn.points_punctured]
    have h1 : tsupport (cutT φ n) ⊆ {z | ((2:ℝ)^n)⁻¹ ≤ ‖z‖} := by
      refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const continuous_norm)
      by_contra h
      refine hz ?_
      show φ z * fillCut ((2:ℂ)^n*z) = 0
      rw [fillCut_zero (not_le.1 h), mul_zero]
    intro z hz
    have h5 : z ∈ points dWin := (cutT φ n).tsupport_subset hz
    refine ⟨by rwa [N21_1Pair.points_diskWin] at h5, ?_⟩
    rintro rfl
    have := h1 hz
    simp only [mem_ofPred_eq, norm_zero] at this
    exact absurd this (not_le.2 (by positivity))
  rw [N2_3R.restrictField_apply punctured_le]
  congr 1
  have h2 : (asTest punctured (cutT φ n : ℂ → ℝ) : ℂ → ℝ) = cutT φ n := N2_3.coe_asTest _ hsupp
  have h3 : (asTest dWin (asTest punctured (cutT φ n : ℂ → ℝ)) : ℂ → ℝ) = cutT φ n := by
    rw [N2_3.coe_asTest _ ((asTest punctured _).tsupport_subset.trans punctured_le), h2]
  exact TestFunction.ext fun z => congrFun h3 z

/-- The field fills the centre if the parts at the centre have small values. -/
theorem fills_of_cap {g : DiskField} (h : ∀ φ : DiskTest, Tendsto (fun n => g (capT φ n)) atTop (𝓝 0)) :
    Fills g := by
  intro φ
  simp only [restrict_cut]
  have h1 : (fun n => g (cutT φ n)) = fun n => g φ - g (capT φ n) := by
    funext n; unfold capT; rw [map_sub]; ring
  rw [h1]
  simpa using (h φ).const_sub (g φ)

theorem fills_iff {g : DiskField} : Fills g ↔ ∀ φ : DiskTest, Tendsto (fun n => g (capT φ n)) atTop (𝓝 0) := by
  refine ⟨fun h φ => ?_, fills_of_cap⟩
  have h1 := (h φ).const_sub (g φ)
  simp only [restrict_cut, sub_self] at h1
  refine h1.congr fun n => ?_
  unfold capT; rw [map_sub]

theorem Fills.add {g k : DiskField} (hg : Fills g) (hk : Fills k) : Fills (g + k) :=
  fills_iff.2 fun φ => by simpa using (fills_iff.1 hg φ).add (fills_iff.1 hk φ)

theorem Fills.sub {g k : DiskField} (hg : Fills g) (hk : Fills k) : Fills (g - k) :=
  fills_iff.2 fun φ => by simpa using (fills_iff.1 hg φ).sub (fills_iff.1 hk φ)

theorem radius_tendsto : Tendsto (fun n : ℕ => 2 * ((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
  have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).const_mul 2
  simpa using this

theorem cap_abs (φ : DiskTest) (n : ℕ) (z : ℂ) : |capT φ n z| ≤ |φ z| := by
  rw [capT_apply, abs_mul]
  have h := fillCut_spec.2.2.2 ((2:ℂ)^n*z)
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩)

/-- A bounded function near the centre gives a field which fills the centre. -/
theorem cap_integral {u : ℂ → ℝ} {B : ℝ} (hu : ∀ z ∈ ball (0 : ℂ) (1/2), |u z| ≤ B) (φ : DiskTest) :
    Tendsto (fun n => ∫ z, u z * capT φ n z) atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hA' : ∀ z, |φ z| ≤ A := hA
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA' 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hu 0 (by simp))
  have hlim : Tendsto (fun n : ℕ => (B * A) * (volume (closedBall (0:ℂ) (2 * ((2:ℝ)^n)⁻¹))).toReal) atTop (𝓝 0) := by
    have h1 : ∀ n : ℕ, (volume (closedBall (0:ℂ) (2 * ((2:ℝ)^n)⁻¹))).toReal = (2 * ((2:ℝ)^n)⁻¹)^2 * π := by
      intro n
      rw [Complex.volume_closedBall]
      simp [ENNReal.toReal_mul]
    simp only [h1]
    have := ((radius_tendsto.pow 2).mul_const π).const_mul (B * A)
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [radius_tendsto.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn
  have h2 : ∫ z, u z * capT φ n z = ∫ z in closedBall (0:ℂ) (2 * ((2:ℝ)^n)⁻¹), u z * capT φ n z := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    rw [mem_closedBall_zero_iff, not_le] at hz
    rw [capT_zero φ hz.le, mul_zero]
  rw [h2]
  refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun z hz => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hu z (closedBall_subset_ball hn hz)) ((cap_abs φ n z).trans (hA' z)) (abs_nonneg _) hB0

/-! ### A derivative of a continuous function -/

theorem fderiv_mul_scale {A B : ℂ → ℝ} (hA : Differentiable ℝ A) (hB : Differentiable ℝ B) (n : ℕ) (z v : ℂ) :
    fderiv ℝ (fun z => A z * B ((2:ℂ)^n*z)) z v =
      fderiv ℝ A z v * B ((2:ℂ)^n*z) + 2^n * (A z * fderiv ℝ B ((2:ℂ)^n*z) v) := by
  have h1 : HasFDerivAt (fun z : ℂ => (2:ℂ)^n*z) (((2:ℝ)^n) • ContinuousLinearMap.id ℝ ℂ) z := by
    have := (hasFDerivAt_id (𝕜 := ℝ) z).const_smul ((2:ℝ)^n)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    show (2:ℂ)^n*w = ((2:ℝ)^n) • w
    rw [Complex.real_smul]; push_cast; rfl
  have h2 := (hA z).hasFDerivAt.mul ((hB ((2:ℂ)^n*z)).hasFDerivAt.comp z h1)
  have h3 : fderiv ℝ (fun z => A z * B ((2:ℂ)^n*z)) z = _ := h2.fderiv
  rw [h3]
  simp
  ring

/-- The bump at the centre as a test function on the plane. -/
def bumpT : TestC :=
  ⟨fun z => 1 - fillCut z, contDiff_const.sub fillCut_spec.1,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) 2) fun z hz => by
      rw [mem_closedBall_zero_iff]
      by_contra h
      refine hz ?_
      show 1 - fillCut z = 0
      rw [fillCut_spec.2.2.1 (by rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; exact (not_le.1 h).le)]
      simp, fun _ _ => trivial⟩

/-- The derivative in the real direction. -/
def dRe (φ : TestC) : TestC := (TestFunction.lineDerivCLM ℝ (1:ℂ) : TestC →L[ℝ] TestC) φ

theorem dRe_apply (φ : TestC) (z : ℂ) : dRe φ z = fderiv ℝ φ z 1 := by
  rw [dRe, TestFunction.lineDerivCLM_apply_of_le le_top]
  exact (φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv

theorem diffT (φ : TestC) : Differentiable ℝ φ := φ.contDiff.differentiable (by simp)

/-- The size of the mixed derivative of the part at the centre. -/
theorem exists_d12_bound (f : TestC) : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) (T : TestC),
    (∀ z, T z = f z * bumpT ((2:ℂ)^n*z)) → ∀ z, |d12 T z| ≤ C * 4^n := by
  obtain ⟨A0, h0⟩ := testC_bounded f
  obtain ⟨A1, h1⟩ := testC_bounded (dRe f)
  obtain ⟨A2, h2⟩ := testC_bounded (dIm f)
  obtain ⟨A3, h3⟩ := testC_bounded (d12 f)
  obtain ⟨B0, k0⟩ := testC_bounded bumpT
  obtain ⟨B1, k1⟩ := testC_bounded (dRe bumpT)
  obtain ⟨B2, k2⟩ := testC_bounded (dIm bumpT)
  obtain ⟨B3, k3⟩ := testC_bounded (d12 bumpT)
  have nn {g : ℂ → ℝ} {M : ℝ} (h : ∀ z, |g z| ≤ M) : 0 ≤ M := (abs_nonneg _).trans (h 0)
  refine ⟨A3*B0 + A2*B1 + (A1*B2 + A0*B3), by
    have := nn h0; have := nn h1; have := nn h2; have := nn h3
    have := nn k0; have := nn k1; have := nn k2; have := nn k3
    positivity, fun n T hT z => ?_⟩
  have hTf : (T : ℂ → ℝ) = fun z => f z * bumpT ((2:ℂ)^n*z) := funext hT
  have e1 : ∀ z, dIm T z = dIm f z * bumpT ((2:ℂ)^n*z) + 2^n * (f z * dIm bumpT ((2:ℂ)^n*z)) := fun z => by
    rw [LQGMetric.GFFExist.dIm_apply, hTf, fderiv_mul_scale (diffT f) (diffT bumpT),
      ← LQGMetric.GFFExist.dIm_apply, ← LQGMetric.GFFExist.dIm_apply]
  have e2 : d12 T z = d12 f z * bumpT ((2:ℂ)^n*z) + 2^n * (dIm f z * dRe bumpT ((2:ℂ)^n*z)) +
      2^n * (dRe f z * dIm bumpT ((2:ℂ)^n*z) + 2^n * (f z * d12 bumpT ((2:ℂ)^n*z))) := by
    have d1 : Differentiable ℝ fun z => dIm f z * bumpT ((2:ℂ)^n*z) :=
      (diffT _).mul ((diffT _).comp (differentiable_const _ |>.mul differentiable_id))
    have d2 : Differentiable ℝ fun z => f z * dIm bumpT ((2:ℂ)^n*z) :=
      (diffT _).mul ((diffT _).comp (differentiable_const _ |>.mul differentiable_id))
    rw [LQGMetric.GFFExist.d12_apply, show (dIm T : ℂ → ℝ) = _ from funext e1,
      show fderiv ℝ (fun z => dIm f z * bumpT ((2:ℂ)^n*z) + 2^n * (f z * dIm bumpT ((2:ℂ)^n*z))) z =
        fderiv ℝ (fun z => dIm f z * bumpT ((2:ℂ)^n*z)) z +
          (2:ℝ)^n • fderiv ℝ (fun z => f z * dIm bumpT ((2:ℂ)^n*z)) z from
        ((d1 z).hasFDerivAt.add ((d2 z).hasFDerivAt.const_smul ((2:ℝ)^n))).fderiv]
    show fderiv ℝ (fun z => dIm f z * bumpT ((2:ℂ)^n*z)) z 1 +
      (2:ℝ)^n * fderiv ℝ (fun z => f z * dIm bumpT ((2:ℂ)^n*z)) z 1 = _
    rw [fderiv_mul_scale (diffT _) (diffT _), fderiv_mul_scale (diffT _) (diffT _),
      ← LQGMetric.GFFExist.d12_apply, ← LQGMetric.GFFExist.d12_apply, ← dRe_apply, ← dRe_apply]
  have h12 : (1:ℝ) ≤ 2^n := one_le_pow₀ one_le_two
  have h4 : (4:ℝ)^n = 2^n * 2^n := by rw [← mul_pow]; norm_num
  have p1 : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
  have p2 : (2:ℝ)^n ≤ 4^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have m {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a*b| ≤ A*B := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  set w := (2:ℂ)^n*z
  have m1 := m (h3 z) (k0 w)
  have m2 := m (h2 z) (k1 w)
  have m3 := m (h1 z) (k2 w)
  have m4 := m (h0 z) (k3 w)
  have q2 : |(2:ℝ)^n| = 2^n := abs_of_pos (by positivity)
  have n1 := (abs_nonneg _).trans m1
  have n2 := (abs_nonneg _).trans m2
  have n3 := (abs_nonneg _).trans m3
  rw [e2]
  calc _ ≤ |d12 f z * bumpT w| + 2^n * |dIm f z * dRe bumpT w| +
        2^n * (|dRe f z * dIm bumpT w| + 2^n * |f z * d12 bumpT w|) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
        · rw [abs_mul, q2]
        · rw [abs_mul, q2]
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (by positivity)
          rw [abs_mul, q2]
    _ ≤ A3*B0 + 2^n * (A2*B1) + 2^n * (A1*B2 + 2^n * (A0*B3)) := by gcongr
    _ = (A3*B0) * 1 + (A2*B1) * 2^n + (A1*B2) * 2^n + (A0*B3) * 4^n := by rw [h4]; ring
    _ ≤ (A3*B0) * 4^n + (A2*B1) * 4^n + (A1*B2) * 4^n + (A0*B3) * 4^n := by gcongr
    _ = _ := by ring

end IGBlueprint.Lib.N40_2Rep
