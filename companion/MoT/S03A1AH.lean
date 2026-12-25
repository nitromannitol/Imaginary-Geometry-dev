import MoT.S03A1AG
import MoT.S10Ca

/-!
# A1a, part H: covariances of the smooth averages, for the kernels `AreaKer`

`cov_mt`: `Cov (h(φ_{ε,t}), h(χ_{ε',u})) = ∬ -log|z-w| φ χ + g(t,u) - α - α'`; `α` comes from the pin and
cancels in differences. Two examples of averages: `bulkBump` and `holeBump`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.S03F1 (kerC Ker pair IsGauss)
open scoped NNReal ENNReal Real

namespace MoT.S03A1A

/-! ## Two averages -/

theorem isMoll_bulkBump : IsMoll bulkBump := by
  have h2 : ∀ w : ℂ, (2 : ℝ) • w = 2 * w := fun w => by rw [Complex.real_smul]; norm_num
  have hp : 0 < ∫ w : ℂ, radialMollifier (2 * w) := by
    have := Measure.integral_comp_smul (volume : Measure ℂ) radialMollifier (2 : ℝ)
    simp only [h2] at this
    rw [this]
    exact smul_pos (by positivity) Lib.N76_1ReadBasics.radial_mollifier_normalizer
  constructor
  · unfold bulkBump
    exact (S10.rm_smooth.comp (contDiff_const.mul contDiff_id)).div_const _
  · exact fun z => div_nonneg (S10.rm_nonneg _) hp.le
  · unfold bulkBump
    rw [integral_div, div_self hp.ne']
  · intro z hz
    unfold bulkBump radialMollifier
    rw [ite_eq_right, zero_div]
    rw [norm_mul, not_lt]; norm_num; linarith
  · intro a z
    unfold bulkBump radialMollifier
    rw [mul_left_comm, norm_mul (a : ℂ), Circle.norm_coe, one_mul]

/-- The bump in `‖z‖²` around `5/8`, before normalization. -/
def ringBump : ContDiffBump (5 / 8 : ℝ) := ⟨1 / 8, 3 / 8, by norm_num, by norm_num⟩

/-- An average with a hole. -/
def holeBump (z : ℂ) : ℝ := ringBump (‖z‖ ^ 2) / ∫ w : ℂ, ringBump (‖w‖ ^ 2)

theorem ringBump_zero {x : ℝ} (h : x ≤ 1 / 4 ∨ 1 ≤ x) : ringBump x = 0 := by
  refine ringBump.zero_of_le_dist ?_
  change 3 / 8 ≤ |x - 5 / 8|
  rcases h with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

theorem hole_holeBump : Hole holeBump := fun z hz => by
  unfold holeBump
  rw [ringBump_zero (Or.inl (by nlinarith [norm_nonneg z])), zero_div]

theorem isMoll_holeBump : IsMoll holeBump := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => ringBump (‖z‖ ^ 2) :=
    ringBump.contDiff.comp (contDiff_norm_sq ℝ)
  have h0 : ∀ z : ℂ, 1 ≤ ‖z‖ → ringBump (‖z‖ ^ 2) = 0 := fun z hz =>
    ringBump_zero (Or.inr (one_le_pow₀ hz))
  have hc : HasCompactSupport fun z : ℂ => ringBump (‖z‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1) fun z hz => by
      rw [mem_closedBall_zero_iff]
      by_contra h
      exact hz (h0 z (not_le.1 h).le)
  have hp : 0 < ∫ w : ℂ, ringBump (‖w‖ ^ 2) := by
    refine hs.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc (fun z => ringBump.nonneg)
      (x := ((√(5 / 8) : ℝ) : ℂ)) ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
    rw [ringBump.one_of_mem_closedBall (Metric.mem_closedBall_self ringBump.rIn_pos.le)]
    exact one_ne_zero
  constructor
  · exact hs.div_const _
  · exact fun z => div_nonneg ringBump.nonneg hp.le
  · unfold holeBump
    rw [integral_div, div_self hp.ne']
  · intro z hz
    unfold holeBump
    rw [h0 z hz, zero_div]
  · intro a z
    unfold holeBump
    rw [norm_mul, Circle.norm_coe, one_mul]

/-! ## Covariances -/

/-- `AreaKer` with given `g`, `a`. -/
structure Split (U : Window) (K g : ℂ → ℂ → ℝ) (a : ℂ → ℝ) : Prop where
  ker : Ker U K
  eq : ∀ z ∈ points U, ∀ w ∈ points U, K z w = -Real.log ‖z - w‖ + g z w - a z - a w
  harm : ∀ w ∈ points U, InnerProductSpace.HarmonicOnNhd (fun z => g z w) (points U)
  gc : ContinuousOn (fun p : ℂ × ℂ => g p.1 p.2) (points U ×ˢ points U)
  ac : ContinuousOn a (points U)

variable {U : Window} {K g : ℂ → ℂ → ℝ} {a : ℂ → ℝ} {φ χ : ℂ → ℝ}

theorem Split.symm (H : Split U K g a) {z w : ℂ} (hz : z ∈ points U) (hw : w ∈ points U) : g z w = g w z := by
  have h1 := H.eq z hz w hw
  have h2 := H.eq w hw z hz
  have h3 := H.ker.symm z w
  rw [norm_sub_rev] at h2
  linarith

theorem Split.gc_right (H : Split U K g a) {t : ℂ} (ht : t ∈ points U) : ContinuousOn (g t) (points U) :=
  H.gc.comp (f := fun w => (t, w)) (by fun_prop) fun w hw => ⟨ht, hw⟩

theorem center_mem {t : ℂ} {s : ℝ} (h : Metric.closedBall t (Real.exp (-s)) ⊆ points U) : t ∈ points U :=
  h (Metric.mem_closedBall_self (Real.exp_pos _).le)

theorem int_comb {f₁ f₂ f₃ f₄ : ℂ → ℝ} (h₁ : Integrable f₁) (h₂ : Integrable f₂) (h₃ : Integrable f₃) (h₄ : Integrable f₄) :
    ∫ x, (f₁ x + f₂ x - f₃ x - f₄ x) = (∫ x, f₁ x) + (∫ x, f₂ x) - (∫ x, f₃ x) - ∫ x, f₄ x := by
  have e1 : ∫ x, (f₁ x + f₂ x) = _ := integral_add h₁ h₂
  have e2 : ∫ x, (f₁ x + f₂ x - f₃ x) = _ := integral_sub (h₁.add h₂) h₃
  have e3 : ∫ x, (f₁ x + f₂ x - f₃ x - f₄ x) = _ := integral_sub ((h₁.add h₂).sub h₃) h₄
  rw [e3, e2, e1]

theorem Split.pair_test (H : Split U K g a) (Hφ : IsMoll φ) {s : ℝ} {t : ℂ}
    (ht : Metric.closedBall t (Real.exp (-s)) ⊆ points U) (B : Test U) :
    pair K (mt U φ s t) B = dl φ s t B + (∫ w, g t w * B w) - (∫ z, a z * mt U φ s t z) * (∫ w, B w) - ∫ w, a w * B w := by
  have hc := mt_coe Hφ ht
  have htU := center_mem ht
  have hAi := S03F1.integrable_test (mt U φ s t)
  have hA1 : ∫ z, mt U φ s t z = 1 := by simp_rw [hc]; exact integral_atScale_one Hφ t s
  have haA := Lib.N4_6FieldCompose.integrable_mul_test H.ac (mt U φ s t)
  set α := ∫ z, a z * mt U φ s t z with hα
  have hkB : Integrable fun w => lgp φ s t w * B w := int_lgp_mul Hφ s t B.continuous B.hasCompactSupport
  have hgB := Lib.N4_6FieldCompose.integrable_mul_test (H.gc_right htU) B
  have haB := Lib.N4_6FieldCompose.integrable_mul_test H.ac B
  have hBi := S03F1.integrable_test B
  have key : ∀ w, ∫ z, K z w * mt U φ s t z * B w = lgp φ s t w * B w + g t w * B w - α * B w - a w * B w := by
    intro w
    by_cases hw : w ∈ points U
    swap
    · simp [S03F1.test_off B hw]
    rw [integral_mul_const]
    have hgA := Lib.N4_6FieldCompose.integrable_mul_test (a := fun z => g z w)
      (fun z hz => ((H.harm w hw z hz).1.continuousAt).continuousWithinAt) (mt U φ s t)
    have hkA : Integrable fun z => kerC z w * mt U φ s t z :=
      integrable_kerC_one (mt U φ s t).continuous (mt U φ s t).hasCompactSupport w
    have e : ∀ z, K z w * mt U φ s t z = kerC z w * mt U φ s t z + g z w * mt U φ s t z - a z * mt U φ s t z -
        a w * mt U φ s t z := by
      intro z
      by_cases hz : z ∈ points U
      · rw [H.eq z hz w hw]; unfold S03F1.kerC; ring
      · simp [S03F1.test_off (mt U φ s t) hz]
    simp_rw [e]
    rw [int_comb hkA hgA haA (hAi.const_mul _), integral_const_mul, hA1, mul_one]
    have e1 : ∫ z, g z w * mt U φ s t z = g t w := by
      simp_rw [hc]; exact mean_harm Hφ U.isOpen (H.harm w hw) ht
    have e2 : ∫ z, kerC z w * mt U φ s t z = lgp φ s t w := by simp_rw [hc]; rfl
    rw [e1, e2, ← hα]; ring
  unfold S03F1.pair
  rw [integral_integral_swap (H.ker.int (mt U φ s t) B)]
  simp_rw [key]
  rw [int_comb hkB hgB (hBi.const_mul α) haB, integral_const_mul]
  rfl

/-- The part of the pin. -/
def al (U : Window) (a : ℂ → ℝ) (φ : ℂ → ℝ) (s : ℝ) (t : ℂ) : ℝ := ∫ z, a z * mt U φ s t z

theorem Split.pair_mt (H : Split U K g a) (Hφ : IsMoll φ) (Hχ : IsMoll χ) {s s' : ℝ} {t u : ℂ}
    (ht : Metric.closedBall t (Real.exp (-s)) ⊆ points U) (hu : Metric.closedBall u (Real.exp (-s')) ⊆ points U) :
    pair K (mt U φ s t) (mt U χ s' u) =
      dl φ s t (atScale χ u s') + g t u - al U a φ s t - al U a χ s' u := by
  have hc := mt_coe Hχ hu
  have htU := center_mem ht
  rw [H.pair_test Hφ ht]
  have e1 : ∫ w, mt U χ s' u w = 1 := by simp_rw [hc]; exact integral_atScale_one Hχ u s'
  have e2 : ∫ w, g t w * mt U χ s' u w = g t u := by
    have h1 : ∀ w, g t w * mt U χ s' u w = g w t * atScale χ u s' w := by
      intro w
      by_cases hw : w ∈ points U
      · rw [hc, H.symm htU hw]
      · rw [← hc, S03F1.test_off _ hw, mul_zero, mul_zero]
    simp_rw [h1]
    rw [mean_harm Hχ U.isOpen (H.harm t htU) hu, H.symm (center_mem hu) htU]
  have e3 : dl φ s t (mt U χ s' u) = dl φ s t (atScale χ u s') := by
    unfold dl; simp_rw [hc]
  rw [e1, e2, e3, mul_one]; rfl

/-- Disjoint disks: the potential of point charges. -/
theorem dl_far (Hφ : IsMoll φ) (Hχ : IsMoll χ) {s s' : ℝ} {t u : ℂ} (h : Real.exp (-s) + Real.exp (-s') < ‖t - u‖) :
    dl φ s t (atScale χ u s') = -Real.log ‖t - u‖ := by
  have h1 : ∀ w, lgp φ s t w * atScale χ u s' w = kerC w t * atScale χ u s' w := by
    intro w
    by_cases hw : Real.exp (-s') ≤ ‖w - u‖
    · rw [atScale_off Hχ hw, mul_zero, mul_zero]
    · rw [lgp_out Hφ]
      · unfold S03F1.kerC; rw [norm_sub_rev]
      · have := norm_add_le (t - w) (w - u)
        rw [sub_add_sub_cancel] at this
        linarith [not_le.1 hw]
  unfold dl
  simp_rw [h1]
  change lgp χ s' u t = _
  rw [lgp_out Hχ, norm_sub_rev]
  rw [norm_sub_rev]; linarith [Real.exp_pos (-s)]

theorem al_le (Hφ : IsMoll φ) {s : ℝ} {t : ℂ} (ht : Metric.closedBall t (Real.exp (-s)) ⊆ points U) {A : ℝ}
    (hA : ∀ z ∈ Metric.closedBall t (Real.exp (-s)), |a z| ≤ A) : |al U a φ s t| ≤ A := by
  unfold al
  simp_rw [mt_coe Hφ ht]
  have h1 : ∫ z, A * atScale φ t s z = A := by rw [integral_const_mul, integral_atScale_one Hφ, mul_one]
  have h2 : ‖∫ z, a z * atScale φ t s z‖ ≤ ∫ z, A * atScale φ t s z :=
    norm_integral_le_of_norm_le ((integrable_atScale Hφ t s).const_mul A) (Eventually.of_forall fun z => ?_)
  · rwa [h1, Real.norm_eq_abs] at h2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (atScale_nonneg Hφ _ _ _)]
  by_cases hz : Real.exp (-s) ≤ ‖z - t‖
  · rw [atScale_off Hφ hz, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (hA z (mem_closedBall_iff_norm.2 (not_le.1 hz).le)) (atScale_nonneg Hφ _ _ _)

end MoT.S03A1A
