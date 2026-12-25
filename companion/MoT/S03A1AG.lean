import MoT.S03A1AF
import MoT.S03F1C

/-!
# A1a, part G: the logarithmic potential of a smooth average

`lgp φ s t w = ∫ -log|z-w| φ_{ε,t}(z) dz`: it is `-log|t-w|` outside the disk, at most `s + C` everywhere, and at
least `s - log 4` on the disk of radius `2ε` for a density at the scale `2ε`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.S03F1 (kerC)
open LQGMetric (logBallFun logBallFun_nonneg integrable_logBallFun)
open scoped NNReal ENNReal Real

namespace MoT.S03A1A

variable {φ : ℂ → ℝ}

theorem IsMoll.zero_of_one_lt (H : IsMoll φ) (z : ℂ) (h : 1 < ‖z‖) : φ z = 0 := H.supp z h.le

theorem IsMoll.compact (H : IsMoll φ) : HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1) fun z hz => by
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hz (H.supp z (not_le.1 h).le)

theorem IsMoll.bdd (H : IsMoll φ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |φ z| ≤ M := by
  obtain ⟨M, hM⟩ := H.smooth.continuous.bounded_above_of_compact_support H.compact
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

theorem IsMoll.integrable (H : IsMoll φ) : Integrable φ :=
  H.smooth.continuous.integrable_of_hasCompactSupport H.compact

/-- Harmonic functions are not changed by the average. -/
theorem mean_harm (H : IsMoll φ) {g : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hg : InnerProductSpace.HarmonicOnNhd g V) {t : ℂ} {s : ℝ} (hB : Metric.closedBall t (Real.exp (-s)) ⊆ V) :
    ∫ z, g z * atScale φ t s z = g t := by
  have h1 := LQGMetric.GM.integral_mul_radial_of_harmonic hV hg hB (ψ := atScale φ 0 s)
    (atScale_smooth H 0 s).continuous
    (fun y hy => atScale_off H (by rw [sub_zero]; exact hy.le))
    (fun a y => by
      unfold atScale
      rw [sub_zero, sub_zero, mul_left_comm, H.radial])
  rw [integral_atScale_one H, mul_one] at h1
  rw [← h1, ← integral_add_left_eq_self (fun z => g z * atScale φ t s z) t]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [atScale, add_sub_cancel_left, sub_zero]

/-- The potential. -/
def lgp (φ : ℂ → ℝ) (s : ℝ) (t w : ℂ) : ℝ := ∫ z, kerC z w * atScale φ t s z

theorem lgp_out (H : IsMoll φ) {s : ℝ} {t w : ℂ} (h : Real.exp (-s) < ‖t - w‖) : lgp φ s t w = -Real.log ‖t - w‖ := by
  refine mean_harm H (V := {w}ᶜ) isOpen_compl_singleton (g := fun z => kerC z w) ?_ ?_
  · intro z hz
    have h1 : InnerProductSpace.HarmonicAt (fun z : ℂ => Real.log ‖z - w‖) z :=
      AnalyticAt.harmonicAt_log_norm (f := fun z : ℂ => z - w) (by fun_prop) (sub_ne_zero.2 hz)
    exact h1.neg
  · intro z hz hzw
    rw [mem_singleton_iff] at hzw
    subst hzw
    rw [mem_closedBall_iff_norm, norm_sub_rev] at hz
    linarith

theorem integrable_kerC_one {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (w : ℂ) :
    Integrable fun z => kerC z w * f z := by
  have h := hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hf QuantumZipper.K3.locallyIntegrable_log_norm w
  have h2 : Integrable fun z => f z * Real.log ‖w - z‖ := h
  refine h2.neg.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.neg_apply, kerC]; rw [norm_sub_rev]; ring

theorem int_lgp (H : IsMoll φ) (s : ℝ) (t w : ℂ) : Integrable fun z => kerC z w * atScale φ t s z :=
  integrable_kerC_one (atScale_smooth H t s).continuous (atScale_compact H t s) w

theorem ae_ne (w : ℂ) : ∀ᵐ z : ℂ, z ≠ w := by
  rw [ae_iff]; simp

/-- Scaling: `lgp φ s t w = s + ∫ -log|z-v| φ(z) dz`, `v = e^s (w-t)`. -/
theorem lgp_scale (H : IsMoll φ) (s : ℝ) (t w : ℂ) :
    lgp φ s t w = s + ∫ z, kerC z ((Real.exp s : ℝ) * (w - t)) * φ z := by
  have hc : ((Real.exp (-s) : ℝ) : ℂ) * ((Real.exp s : ℝ) : ℂ) = 1 := by exact_mod_cast exp_cancel s
  set v : ℂ := (Real.exp s : ℝ) * (w - t) with hv
  unfold lgp
  rw [integral_atScale φ t s fun z => kerC z w]
  have e : ∀ᵐ z : ℂ, kerC (t + (Real.exp (-s) : ℝ) * z) w * φ z = s * φ z + kerC z v * φ z := by
    filter_upwards [ae_ne v] with z hz
    have e1 : t + ((Real.exp (-s) : ℝ) : ℂ) * z - w = ((Real.exp (-s) : ℝ) : ℂ) * (z - v) := by
      rw [hv, mul_sub, ← mul_assoc, hc]; ring
    unfold S03F1.kerC
    rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 (sub_ne_zero.2 hz)), Real.log_exp]
    ring
  rw [integral_congr_ae e, integral_add (H.integrable.const_mul _) (integrable_kerC_one H.smooth.continuous H.compact _),
    integral_const_mul, H.mass, mul_one]

theorem lgp_le (H : IsMoll φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s t w, lgp φ s t w ≤ s + C := by
  obtain ⟨M, hM0, hM⟩ := H.bdd
  refine ⟨M * ∫ z, logBallFun z, mul_nonneg hM0 (integral_nonneg logBallFun_nonneg), fun s t w => ?_⟩
  rw [lgp_scale H]
  set v : ℂ := (Real.exp s : ℝ) * (w - t)
  have h1 : Integrable fun z => M * logBallFun (z - v) := (integrable_logBallFun.comp_sub_right v).const_mul M
  have h2 := integral_mono (integrable_kerC_one H.smooth.continuous H.compact v) h1 fun z => ?_
  · rw [integral_const_mul, integral_sub_right_eq_self (fun z => logBallFun z) v] at h2
    linarith
  · change kerC z v * φ z ≤ M * logBallFun (z - v)
    have h3 := H.nonneg z
    have h4 := (le_abs_self _).trans (hM z)
    have h5 := logBallFun_nonneg (z - v)
    by_cases h : ‖z - v‖ ≤ 1
    · have : kerC z v ≤ logBallFun (z - v) := by
        unfold LQGMetric.logBallFun S03F1.kerC
        rw [indicator_of_mem (by simpa using h)]
        exact neg_le_abs _
      nlinarith
    · have : kerC z v ≤ 0 := neg_nonpos.2 (Real.log_nonneg (not_le.1 h).le)
      nlinarith [mul_nonneg hM0 h5]

theorem lgp_ge (H : IsMoll φ) {s : ℝ} {t w : ℂ} (h : ‖t - w‖ ≤ Real.exp (-s)) : s - Real.log 2 ≤ lgp φ s t w := by
  have h1 : ∫ z, (s - Real.log 2) * atScale φ t s z = s - Real.log 2 := by
    rw [integral_const_mul, integral_atScale_one H, mul_one]
  rw [← h1]
  refine integral_mono_ae ((integrable_atScale H t s).const_mul _) (int_lgp H s t w) ?_
  filter_upwards [ae_ne w] with z hz
  by_cases hA : Real.exp (-s) ≤ ‖z - t‖
  · rw [atScale_off H hA, mul_zero, mul_zero]
  refine mul_le_mul_of_nonneg_right ?_ (atScale_nonneg H _ _ _)
  have h2 : ‖z - w‖ ≤ 2 * Real.exp (-s) := by
    have := norm_add_le (z - t) (t - w)
    rw [sub_add_sub_cancel] at this
    linarith [not_le.1 hA]
  have h3 := Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 hz)) h2
  rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h3
  unfold S03F1.kerC
  linarith

/-- The potential at a finer scale is not much larger. -/
theorem lgp_cmp (H : IsMoll φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : ℂ → ℝ, IsMoll ψ → ∀ σ s : ℝ, σ ≤ s → s ≤ σ + 2 → ∀ t w,
    lgp φ s t w ≤ lgp ψ σ t w + C := by
  obtain ⟨C, hC, h⟩ := lgp_le H
  have hl := Real.log_pos one_lt_two
  refine ⟨C + 2 + Real.log 2, by positivity, fun ψ Hψ σ s h1 h2 t w => ?_⟩
  by_cases hw : ‖t - w‖ ≤ Real.exp (-σ)
  · linarith [h s t w, lgp_ge Hψ hw]
  · rw [lgp_out Hψ (not_le.1 hw), lgp_out H ((Real.exp_le_exp.2 (neg_le_neg h1)).trans_lt (not_le.1 hw))]
    linarith

/-! ## Double integrals -/

/-- `∬ -log|z-w| φ_{ε,t}(z) χ(w)`. -/
def dl (φ : ℂ → ℝ) (s : ℝ) (t : ℂ) (χ : ℂ → ℝ) : ℝ := ∫ w, lgp φ s t w * χ w

theorem int_dbl {f χ : ℂ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) : Integrable (fun p : ℂ × ℂ => kerC p.1 p.2 * f p.1 * χ p.2) (volume.prod volume) := by
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfc
  obtain ⟨N, hN⟩ := hχ.bounded_above_of_compact_support hχc
  obtain ⟨R, hR⟩ := (hfc.isCompact.isBounded.union hχc.isCompact.isBounded).subset_closedBall (0 : ℂ)
  refine S03F1.integrable_kerC hf.measurable hχ.measurable hM hN (R := R) (fun z hz => ?_) fun z hz => ?_
  · refine image_eq_zero_of_notMem_tsupport fun h => ?_
    exact absurd (mem_closedBall_zero_iff.1 (hR (Or.inl h))) (not_le.2 hz)
  · refine image_eq_zero_of_notMem_tsupport fun h => ?_
    exact absurd (mem_closedBall_zero_iff.1 (hR (Or.inr h))) (not_le.2 hz)

theorem int_lgp_mul (H : IsMoll φ) (s : ℝ) (t : ℂ) {χ : ℂ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    Integrable fun w => lgp φ s t w * χ w := by
  refine (int_dbl (atScale_smooth H t s).continuous (atScale_compact H t s) hχ hχc).integral_prod_right.congr
    (Eventually.of_forall fun w => ?_)
  change ∫ z, kerC z w * atScale φ t s z * χ w = _
  rw [integral_mul_const]; rfl

theorem pair_kerC (H : IsMoll φ) (s : ℝ) (t : ℂ) {χ : ℂ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    S03F1.pair kerC (atScale φ t s) χ = dl φ s t χ := by
  unfold S03F1.pair dl
  rw [integral_integral_swap (int_dbl (atScale_smooth H t s).continuous (atScale_compact H t s) hχ hχc)]
  exact integral_congr_ae (Eventually.of_forall fun w => integral_mul_const _ _)

theorem dl_cmp (H : IsMoll φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : ℂ → ℝ, IsMoll ψ → ∀ σ s : ℝ, σ ≤ s → s ≤ σ + 2 → ∀ t,
    ∀ χ : ℂ → ℝ, Continuous χ → HasCompactSupport χ → (∀ z, 0 ≤ χ z) → ∫ z, χ z = 1 → dl φ s t χ ≤ dl ψ σ t χ + C := by
  obtain ⟨C, hC, h⟩ := lgp_cmp H
  refine ⟨C, hC, fun ψ Hψ σ s h1 h2 t χ c1 c2 c3 c4 => ?_⟩
  have hi := c1.integrable_of_hasCompactSupport c2 (μ := volume)
  have e : dl ψ σ t χ + C = ∫ w, (lgp ψ σ t w * χ w + C * χ w) := by
    rw [integral_add (int_lgp_mul Hψ σ t c1 c2) (hi.const_mul C), integral_const_mul, c4, mul_one]; rfl
  rw [e]
  refine integral_mono (int_lgp_mul H s t c1 c2) ((int_lgp_mul Hψ σ t c1 c2).add (hi.const_mul C)) fun w => ?_
  change lgp φ s t w * χ w ≤ lgp ψ σ t w * χ w + C * χ w
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (h ψ Hψ σ s h1 h2 t w) (c3 w)

/-- `Var (log-correlated) = s + I_φ`. -/
theorem dl_self (H : IsMoll φ) (s : ℝ) (t : ℂ) : dl φ s t (atScale φ t s) = s + logEnergy φ := by
  have hc : ((Real.exp s : ℝ) : ℂ) * ((Real.exp (-s) : ℝ) : ℂ) = 1 := by
    rw [mul_comm]; exact_mod_cast exp_cancel s
  unfold dl
  rw [integral_atScale φ t s (lgp φ s t)]
  have e : ∀ z, lgp φ s t (t + (Real.exp (-s) : ℝ) * z) * φ z = s * φ z + (∫ w, kerC w z * φ w) * φ z := fun z => by
    rw [lgp_scale H, add_sub_cancel_left, ← mul_assoc, hc, one_mul, add_mul]
  simp_rw [e]
  have i2 := (int_dbl H.smooth.continuous H.compact H.smooth.continuous H.compact).integral_prod_right
  have e2 : ∀ z, ∫ w, kerC w z * φ w * φ z = (∫ w, kerC w z * φ w) * φ z := fun z => integral_mul_const _ _
  simp only [e2] at i2
  rw [integral_add (H.integrable.const_mul _) i2, integral_const_mul, H.mass, mul_one]
  congr 1
  unfold logEnergy
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [S03F1.kerC]
  rw [norm_sub_rev]; ring

/-- An average with a hole: it vanishes on the disk of radius `1/2`. -/
def Hole (ψ : ℂ → ℝ) : Prop := ∀ z, ‖z‖ ≤ 1 / 2 → ψ z = 0

/-- `∬` of an average at scale `ε` with the average with a hole at scale `2ε`: exact, the same for all `φ`. -/
theorem dl_hole (H : IsMoll φ) {ψ : ℂ → ℝ} (Hψ : IsMoll ψ) (hh : Hole ψ) {σ s : ℝ} (h : σ + Real.log 2 ≤ s) (t : ℂ) :
    dl φ s t (atScale ψ t σ) = ∫ w, -Real.log ‖t - w‖ * atScale ψ t σ w ∧
      σ ≤ dl φ s t (atScale ψ t σ) ∧ dl φ s t (atScale ψ t σ) ≤ σ + Real.log 2 := by
  have key : ∀ w, atScale ψ t σ w ≠ 0 → Real.exp (-σ) / 2 < ‖t - w‖ ∧ ‖t - w‖ < Real.exp (-σ) := by
    intro w hw
    constructor
    · by_contra hc
      refine hw ?_
      unfold atScale
      rw [hh, mul_zero]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos σ), norm_sub_rev]
      have := mul_le_mul_of_nonneg_left (not_lt.1 hc) (Real.exp_pos σ).le
      linarith [exp_cancel σ]
    · by_contra hc
      exact hw (atScale_off Hψ (by rw [norm_sub_rev]; exact not_lt.1 hc))
  have hs : Real.exp (-s) ≤ Real.exp (-σ) / 2 := by
    have : Real.exp (-(σ + Real.log 2)) = Real.exp (-σ) / 2 := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log two_pos]; rfl
    rw [← this]; exact Real.exp_le_exp.2 (by linarith)
  have e : ∀ w, lgp φ s t w * atScale ψ t σ w = -Real.log ‖t - w‖ * atScale ψ t σ w := fun w => by
    by_cases hw : atScale ψ t σ w = 0
    · rw [hw, mul_zero, mul_zero]
    · rw [lgp_out H (hs.trans_lt (key w hw).1)]
  have hi := int_lgp_mul H s t (atScale_smooth Hψ t σ).continuous (atScale_compact Hψ t σ)
  have hψ := integrable_atScale Hψ t σ
  have hm := integral_atScale_one Hψ t σ
  refine ⟨integral_congr_ae (Eventually.of_forall e), ?_, ?_⟩
  · have := integral_mono (hψ.const_mul σ) hi fun w => ?_
    · rwa [integral_const_mul, hm, mul_one] at this
    · change σ * _ ≤ _
      rw [e]
      by_cases hw : atScale ψ t σ w = 0
      · rw [hw, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right ?_ (atScale_nonneg Hψ _ _ _)
        have h0 : 0 < ‖t - w‖ := (by positivity : (0 : ℝ) < Real.exp (-σ) / 2).trans (key w hw).1
        have := Real.log_le_log h0 (key w hw).2.le
        rw [Real.log_exp] at this; linarith
  · have := integral_mono hi (hψ.const_mul (σ + Real.log 2)) fun w => ?_
    · rwa [integral_const_mul, hm, mul_one] at this
    · change _ ≤ (σ + Real.log 2) * _
      rw [e]
      by_cases hw : atScale ψ t σ w = 0
      · rw [hw, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right ?_ (atScale_nonneg Hψ _ _ _)
        have := Real.log_le_log (by positivity) (key w hw).1.le
        rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at this; linarith

end MoT.S03A1A
