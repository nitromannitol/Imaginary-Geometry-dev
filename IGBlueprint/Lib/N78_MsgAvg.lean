import InteractingSLE.GFF.LocalSets.PointVariance
import QuantumZipper.Proofs.Field.PairAffBasic

/-!
# Node 78.1, `GreenStep`: the averages over balls

`av y r` is the density of the average over the ball of radius `r` at `y`: it is `≥ 0`, has mass one, is at most `Mb / r ^ 2` and vanishes off the ball.
`av_inv`: its mean of `1 / ‖b - a‖` is at most a constant over `r`, for every `a`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal NNReal
open InteractingSLE.GFF (bumpFun bumpMass bumpMass_pos bumpFun_nonneg bumpFun_le bumpFun_eq_zero contDiff_bumpFun integral_bumpFun hasCompactSupport_bumpFun
  tsupport_bumpFun_subset)

namespace IGBlueprint.Lib.N78_Msg

/-- The density of the average. -/
def av (y : ℂ) (r : ℝ) (z : ℂ) : ℝ := (r ^ 2 * bumpMass)⁻¹ * bumpFun y r z

variable {y a : ℂ} {r : ℝ}

theorem av_nonneg (z : ℂ) : 0 ≤ av y r z :=
  mul_nonneg (inv_nonneg.2 (mul_nonneg (sq_nonneg _) bumpMass_pos.le)) (bumpFun_nonneg _ _ _)

theorem av_cont : Continuous (av y r) := continuous_const.mul (contDiff_bumpFun y r).continuous

theorem av_supp (hr : 0 < r) : tsupport (av y r) ⊆ closedBall y r :=
  (closure_mono (Function.support_mul_subset_right _ _)).trans (tsupport_bumpFun_subset hr)

theorem av_comp (hr : 0 < r) : HasCompactSupport (av y r) := (hasCompactSupport_bumpFun hr).mul_left

theorem av_zero (hr : 0 < r) {z : ℂ} (hz : z ∉ closedBall y r) : av y r z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (av_supp hr h)

theorem av_int (hr : 0 < r) : Integrable (av y r) := av_cont.integrable_of_hasCompactSupport (av_comp hr)

theorem av_mass (hr : 0 < r) : ∫ z, av y r z = 1 := by
  unfold av
  have h := bumpMass_pos
  rw [integral_const_mul, integral_bumpFun hr, inv_mul_cancel₀ (by positivity)]

/-- The height of the average of radius one. -/
def Mb : ℝ := expNegInvGlue 1 / bumpMass

theorem Mb_nonneg : 0 ≤ Mb := div_nonneg (expNegInvGlue.nonneg _) bumpMass_pos.le

theorem av_le (hr : 0 < r) (z : ℂ) : av y r z ≤ Mb / r ^ 2 := by
  have h := bumpMass_pos
  calc av y r z ≤ (r ^ 2 * bumpMass)⁻¹ * expNegInvGlue 1 := mul_le_mul_of_nonneg_left (bumpFun_le _ _ _) (by positivity)
    _ = Mb / r ^ 2 := by unfold Mb; field_simp

theorem av_lmass (hr : 0 < r) : ∫⁻ z, ENNReal.ofReal (av y r z) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (av_int hr) (Eventually.of_forall av_nonneg), av_mass hr, ENNReal.ofReal_one]

/-- `1 / ‖z‖` over a ball at its centre. -/
theorem inv_ball (r : ℝ) : ∫⁻ z : ℂ, (ball (0 : ℂ) r).indicator (fun z => ENNReal.ofReal ‖z‖⁻¹) z ≤ ENNReal.ofReal (r * (2 * π)) := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hmeas : MeasurableSet (Ioo (0 : ℝ) r ×ˢ (univ : Set ℝ)) := measurableSet_Ioo.prod MeasurableSet.univ
  calc ∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 • (ball (0 : ℂ) r).indicator (fun z => ENNReal.ofReal ‖z‖⁻¹) (Complex.polarCoord.symm p)
      ≤ ∫⁻ p in Complex.polarCoord.target, (Ioo (0 : ℝ) r ×ˢ (univ : Set ℝ)).indicator (fun _ => 1) p := by
        refine lintegral_mono fun p => ?_
        rw [smul_eq_mul]
        rcases le_or_gt p.1 0 with h0 | h0
        · simp [ENNReal.ofReal_of_nonpos h0]
        by_cases hb : Complex.polarCoord.symm p ∈ ball (0 : ℂ) r
        · have h1 : p.1 < r := by
            simpa [mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos h0] using hb
          rw [indicator_of_mem hb, indicator_of_mem (show p ∈ Ioo (0 : ℝ) r ×ˢ univ from ⟨⟨h0, h1⟩, trivial⟩), Complex.norm_polarCoord_symm, abs_of_pos h0,
            ← ENNReal.ofReal_mul h0.le, mul_inv_cancel₀ h0.ne', ENNReal.ofReal_one]
        · rw [indicator_of_notMem hb, mul_zero]; exact zero_le
    _ = volume ((Ioo (0 : ℝ) r ×ˢ (univ : Set ℝ)) ∩ Complex.polarCoord.target) := by
        rw [lintegral_indicator_const hmeas, Measure.restrict_apply hmeas, one_mul]
    _ ≤ volume (Ioo (0 : ℝ) r ×ˢ Ioo (-π) π) := by
        gcongr
        rintro p ⟨⟨h1, -⟩, h2⟩
        rw [Complex.polarCoord_target] at h2
        exact ⟨h1, h2.2⟩
    _ = ENNReal.ofReal (r * (2 * π)) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul' (by linarith [Real.pi_pos])]
        congr 1; ring

/-- The constant of `av_inv`. -/
def Kb : ℝ := Mb * (2 * π) + 1

theorem Kb_pos : 0 < Kb := by have := Mb_nonneg; unfold Kb; positivity

/-- **The mean of the inverse distance.** -/
theorem av_inv (hr : 0 < r) (a : ℂ) : ∫⁻ b, ENNReal.ofReal (av y r b) * ENNReal.ofReal ‖b - a‖⁻¹ ≤ ENNReal.ofReal (Kb / r) := by
  set g : ℂ → ℝ≥0∞ := (ball (0 : ℂ) r).indicator fun z => ENNReal.ofReal ‖z‖⁻¹ with hg
  have hM := Mb_nonneg
  have hpt : ∀ b, ENNReal.ofReal (av y r b) * ENNReal.ofReal ‖b - a‖⁻¹ ≤ ENNReal.ofReal (Mb / r ^ 2) * g (b - a) + ENNReal.ofReal (av y r b) * ENNReal.ofReal r⁻¹ := fun b => by
    by_cases hb : b - a ∈ ball (0 : ℂ) r
    · rw [show g (b - a) = _ from indicator_of_mem hb _]
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (av_le hr b)) le_rfl).trans le_self_add
    · refine le_trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (inv_anti₀ hr ?_))) le_add_self
      simpa [mem_ball, dist_zero_right] using hb
  have hm : Measurable fun b => ENNReal.ofReal (av y r b) * ENNReal.ofReal r⁻¹ := (av_cont.measurable.ennreal_ofReal).mul_const _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, av_lmass hr, one_mul,
    lintegral_sub_right_eq_self g a]
  refine (add_le_add (mul_le_mul' le_rfl (inv_ball r)) le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  unfold Kb; field_simp

/-- **The double mean of a kernel** with a singularity of this kind. -/
theorem av_double (hr : 0 < r) {G : ℂ × ℂ → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hG : ∀ p : ℂ × ℂ, p.1 ∈ closedBall y r → p.2 ∈ closedBall y r → p.1 ≠ p.2 → G p ≤ 1 + k * ‖p.2 - p.1‖⁻¹) :
    ∫ p, av y r p.1 * av y r p.2 * G p ∂((volume : Measure ℂ).prod volume) ≤ 1 + k * Kb / r := by
  have hK := Kb_pos
  have hC : 0 ≤ 1 + k * Kb / r := by positivity
  by_cases hi : Integrable (fun p : ℂ × ℂ => av y r p.1 * av y r p.2 * G p) ((volume : Measure ℂ).prod volume)
  swap
  · rw [integral_undef hi]; exact hC
  have hd : ∀ᵐ p ∂((volume : Measure ℂ).prod volume), p.1 ≠ p.2 := LQGMetric.ae_ne_diag
  have h1 : ∫ p, av y r p.1 * av y r p.2 * G p ∂((volume : Measure ℂ).prod volume) ≤
      (∫⁻ p, ENNReal.ofReal (av y r p.1 * av y r p.2 * G p) ∂((volume : Measure ℂ).prod volume)).toReal := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    exact sub_le_self _ ENNReal.toReal_nonneg
  refine h1.trans (ENNReal.toReal_le_of_le_ofReal hC ?_)
  have hma : Measurable fun b => ENNReal.ofReal (av y r b) := av_cont.measurable.ennreal_ofReal
  have hmi : Measurable fun p : ℂ × ℂ => ENNReal.ofReal ‖p.2 - p.1‖⁻¹ := ((measurable_snd.sub measurable_fst).norm.inv).ennreal_ofReal
  have hF : Measurable fun p : ℂ × ℂ => ENNReal.ofReal (av y r p.1) * (ENNReal.ofReal (av y r p.2) + ENNReal.ofReal k * (ENNReal.ofReal (av y r p.2) * ENNReal.ofReal ‖p.2 - p.1‖⁻¹)) :=
    (hma.comp measurable_fst).mul ((hma.comp measurable_snd).add (((hma.comp measurable_snd).mul hmi).const_mul _))
  calc ∫⁻ p, ENNReal.ofReal (av y r p.1 * av y r p.2 * G p) ∂((volume : Measure ℂ).prod volume)
      ≤ ∫⁻ p, ENNReal.ofReal (av y r p.1) * (ENNReal.ofReal (av y r p.2) + ENNReal.ofReal k * (ENNReal.ofReal (av y r p.2) * ENNReal.ofReal ‖p.2 - p.1‖⁻¹))
          ∂((volume : Measure ℂ).prod volume) := by
        refine lintegral_mono_ae (hd.mono fun p hp => ?_)
        have ha := av_nonneg (y := y) (r := r) p.1
        have hb := av_nonneg (y := y) (r := r) p.2
        by_cases h2 : p.1 ∈ closedBall y r
        · by_cases h3 : p.2 ∈ closedBall y r
          · rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_add hb (by positivity), ← ENNReal.ofReal_mul ha]
            refine ENNReal.ofReal_le_ofReal ?_
            calc av y r p.1 * av y r p.2 * G p ≤ av y r p.1 * av y r p.2 * (1 + k * ‖p.2 - p.1‖⁻¹) := mul_le_mul_of_nonneg_left (hG p h2 h3 hp) (mul_nonneg ha hb)
              _ = _ := by ring
          · rw [av_zero hr h3, mul_zero, zero_mul, ENNReal.ofReal_zero]; exact zero_le
        · rw [av_zero hr h2, zero_mul, zero_mul, ENNReal.ofReal_zero]; exact zero_le
    _ = ∫⁻ a, ∫⁻ b, ENNReal.ofReal (av y r a) * (ENNReal.ofReal (av y r b) + ENNReal.ofReal k * (ENNReal.ofReal (av y r b) * ENNReal.ofReal ‖b - a‖⁻¹)) :=
        lintegral_prod _ hF.aemeasurable
    _ ≤ ∫⁻ a, ENNReal.ofReal (av y r a) * ENNReal.ofReal (1 + k * Kb / r) := by
        refine lintegral_mono fun a => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hma, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, av_lmass hr]
        refine mul_le_mul' le_rfl ((add_le_add le_rfl (mul_le_mul' le_rfl (av_inv hr a))).trans (le_of_eq ?_))
        rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), mul_div_assoc]
    _ = ENNReal.ofReal (1 + k * Kb / r) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, av_lmass hr, one_mul]

/-- The double mean of a small kernel. -/
theorem av_small {z : ℂ} {s : ℝ} (hr : 0 < r) (hs : 0 < s) {G : ℂ × ℂ → ℝ} {ε : ℝ}
    (hG : ∀ p : ℂ × ℂ, p.1 ∈ closedBall y r → p.2 ∈ closedBall z s → |G p| ≤ ε) :
    |∫ p, av y r p.1 * av z s p.2 * G p ∂((volume : Measure ℂ).prod volume)| ≤ ε := by
  have hi : Integrable (fun p : ℂ × ℂ => av y r p.1 * av z s p.2 * ε) ((volume : Measure ℂ).prod volume) := ((av_int hr).mul_prod (av_int hs)).mul_const ε
  have h := norm_integral_le_of_norm_le (f := fun p : ℂ × ℂ => av y r p.1 * av z s p.2 * G p) hi (Eventually.of_forall fun p => by
    have ha := av_nonneg (y := y) (r := r) p.1
    have hb := av_nonneg (y := z) (r := s) p.2
    by_cases h2 : p.1 ∈ closedBall y r
    · by_cases h3 : p.2 ∈ closedBall z s
      · rw [norm_mul, Real.norm_of_nonneg (mul_nonneg ha hb), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hG p h2 h3) (mul_nonneg ha hb)
      · simp [av_zero hs h3]
    · simp [av_zero hr h2])
  rw [integral_mul_const, integral_prod_mul, av_mass hr, av_mass hs, one_mul, one_mul] at h
  rwa [← Real.norm_eq_abs]

end IGBlueprint.Lib.N78_Msg
