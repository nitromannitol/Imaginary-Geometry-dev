import MoT.S07N4H
import MoT.S15A22E
import MoT.Sk15Def

/-!
# 15.A1, part B: the gap as a Bessel process on the space of drivers

`mu γ W`: the law of the driver on `C([0,∞), ℝ)`. On this space `X_t = (V_t - w_t)/γ` is, for EVERY path, a Bessel path of coefficient `W/γ²` driven by
`BB` (`bessel`), and under `mu` the process `BB` is a Brownian motion (`brown`). `X` and the driver are adapted to the augmented filtration `FF` of `BB`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A1

open MoT.S15A22 MoT.Sk15
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

variable {w : Dr} {γ W : ℝ} {T t s v r : ℝ≥0}

/-- The law of the driver. -/
def mu (γ W : ℝ) : Measure Dr := (fwdLaw γ W).map drv

/-- The normalized gap. -/
def X (γ : ℝ) (t : ℝ≥0) (w : Dr) : ℝ := gap0 w t / γ

/-- `∫₀ᵗ 1/X`. -/
def JJ (γ : ℝ) (t : ℝ≥0) (w : Dr) : ℝ := ∫ r in (0 : ℝ)..t, (X γ r.toNNReal w)⁻¹

/-- The Brownian motion which drives the gap. -/
def BB (γ W : ℝ) (t : ℝ≥0) (w : Dr) : ℝ := X γ t w - W / γ ^ 2 * JJ γ t w

theorem continuous_X (γ : ℝ) (w : Dr) : Continuous (X γ · w) := (gap0 w).continuous.div_const γ

theorem X_nonneg (hγ : 0 < γ) (t : ℝ≥0) (w : Dr) : 0 ≤ X γ t w := div_nonneg (gap0_nonneg w t) hγ.le

/-! ## Every path is a Bessel path -/

theorem null_im (w : Dr) {S : Set ℝ} (h : ∀ r ∈ S, 0 ≤ r ∧ im 0 w r.toNNReal = w r.toNNReal) : volume S = 0 := by
  refine measure_mono_null (t := {t : ℝ | 0 ≤ t ∧ rightImg (rl w) 0 t = rl w t}) (fun r hr => ?_) (volume_rightImg_eq_zero (continuous_rl w) 0)
  obtain ⟨h1, h2⟩ := h r hr
  refine ⟨h1, ?_⟩
  rw [im_apply, Real.coe_toNNReal r h1] at h2
  exact h2

theorem inv_X (γ : ℝ) (w : Dr) (r : ℝ≥0) : (X γ r w)⁻¹ = γ / 2 * (2 / (im 0 w r - w r)) := by
  rw [X, gap0_apply, inv_div]; ring

theorem ae_deriv_im (w : Dr) : ∀ᵐ r : ℝ, 0 < r → HasDerivAt (rightImg (rl w) 0) (2 / (rightImg (rl w) 0 r - rl w r)) r := by
  have h := volume_rightImg_eq_zero (continuous_rl w) 0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with r hr h0
  exact hasDerivAt_rightImg (continuous_rl w) h0 fun e => hr ⟨h0.le, e⟩

theorem im_toNNReal (w : Dr) {r : ℝ} (hr : 0 ≤ r) : im 0 w r.toNNReal - w r.toNNReal = rightImg (rl w) 0 r - rl w r := by
  rw [im_apply, Real.coe_toNNReal r hr]; rfl

theorem integrable_im (w : Dr) (t : ℝ≥0) : IntervalIntegrable (fun r : ℝ => 2 / (im 0 w r.toNNReal - w r.toNNReal)) volume 0 t := by
  have hm : MonotoneOn (rightImg (rl w) 0) (uIcc 0 (t : ℝ)) := fun a ha b hb hab => by
    rw [uIcc_of_le t.coe_nonneg] at ha
    exact rightImg_mono_time (continuous_rl w) 0 ha.1 hab
  refine hm.intervalIntegrable_deriv.congr_ae ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
  filter_upwards [ae_deriv_im w] with r hr hr'
  rw [uIoc_of_le t.coe_nonneg] at hr'
  rw [(hr hr'.1).deriv, im_toNNReal w hr'.1.le]

theorem integrable_X (γ : ℝ) (w : Dr) (t : ℝ≥0) : IntervalIntegrable (fun r : ℝ => (X γ r.toNNReal w)⁻¹) volume 0 t := by
  simp only [inv_X γ]; exact (integrable_im w t).const_mul _

theorem continuous_JJ (γ : ℝ) (w : Dr) : Continuous (JJ γ · w) := by
  have h : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ => (X γ r.toNNReal w)⁻¹) volume a b := by
    have h0 : ∀ b : ℝ, IntervalIntegrable (fun r : ℝ => (X γ r.toNNReal w)⁻¹) volume 0 b := fun b => by
      rcases le_total 0 b with hb | hb
      · lift b to ℝ≥0 using hb; exact integrable_X γ w b
      · refine (intervalIntegrable_const (c := (X γ 0 w)⁻¹)).congr fun r hr => ?_
        rw [uIoc_of_ge hb] at hr
        show _ = _
        rw [Real.toNNReal_of_nonpos hr.2]
    exact fun a b => (h0 a).symm.trans (h0 b)
  exact (intervalIntegral.continuous_primitive h 0).comp NNReal.continuous_coe

theorem continuous_BB (γ : ℝ) (W : ℝ) (w : Dr) : Continuous (BB γ W · w) :=
  (continuous_X γ w).sub (continuous_const.mul (continuous_JJ γ w))

/-- **Every path of the gap is a Bessel path.** -/
theorem bessel (hγ : 0 < γ) (W : ℝ) (w : Dr) : InteractingSLE.Bessel.IsBesselPath (W / γ ^ 2) 0 (BB γ W · w) (X γ · w) := by
  refine ⟨continuous_X γ w, fun t => X_nonneg hγ t w, ?_, integrable_X γ w, fun t => ?_⟩
  · refine null_im w fun r hr => ⟨hr.1, ?_⟩
    have h1 : X γ r.toNNReal w = 0 := hr.2
    rw [X, gap0_apply, div_eq_zero_iff] at h1
    exact sub_eq_zero.1 (h1.resolve_right hγ.ne')
  · have e : ∫ s in (0 : ℝ)..t, W / γ ^ 2 / X γ s.toNNReal w = W / γ ^ 2 * JJ γ t w := by
      rw [JJ, ← intervalIntegral.integral_const_mul]; simp only [div_eq_mul_inv]
    show X γ t w = 0 + BB γ W t w + _
    rw [e]; unfold BB; ring

/-! ## Measurability -/

theorem measurable_X (γ : ℝ) (t : ℝ≥0) : Measurable (X γ t) := ((measurable_ev t).comp measurable_gap0D).div_const γ

theorem measurable_JJ (γ : ℝ) (t : ℝ≥0) : Measurable (JJ γ t) := S07N4.measurable_primitive t (fun s _ => measurable_X γ s) (continuous_X γ)

theorem measurable_BB (γ W : ℝ) (t : ℝ≥0) : Measurable (BB γ W t) := (measurable_X γ t).sub ((measurable_JJ γ t).const_mul _)

/-! ## The law -/

theorem sq_pos (hγ : 0 < γ) : 0 < γ ^ 2 := by positivity

theorem prob_fwd (hγ : 0 < γ) (W : ℝ) : IsProbabilityMeasure (fwdLaw γ W) :=
  Lib.StageLaw.isProbabilityMeasure_stageLaw (sq_pos hγ) (fw_ordered _)

theorem prob_mu (hγ : 0 < γ) (W : ℝ) : IsProbabilityMeasure (mu γ W) :=
  have := prob_fwd hγ W
  (Measure.isProbabilityMeasure_map_iff measurable_drv.aemeasurable).2 inferInstance

/-- For a sample of the forward law the driver of the gap is `-b`, and `V = ∫ 2/(V - w)`. -/
theorem smp_facts (hγ : 0 < γ) {b : ℝ≥0 → ℝ} (h : Smp (γ ^ 2) (W - 2) w b) :
    (∀ t, BB γ W t w = -b t) ∧ ∀ t, im 0 w t = 2 / γ * JJ γ t w := by
  have hV : ∀ t : ℝ≥0, im 0 w t = ∫ r in (0 : ℝ)..t, 2 / (im 0 w r.toNNReal - w r.toNNReal) := fun t => by
    have h1 := h.sR t
    unfold forceDefect at h1
    have e0 : rightImg (hatD w).realDriver 0 ((0 : ℝ≥0) : ℝ) = 0 := im_zero h.zero le_rfl
    have h1 : rightImg (hatD w).realDriver 0 t - rightImg (hatD w).realDriver 0 ((0 : ℝ≥0) : ℝ) - _ = 0 := h1
    rw [e0, sub_zero] at h1
    refine (sub_eq_zero.1 h1).trans (intervalIntegral.integral_congr fun r _ => ?_)
    show 2 / (rightImg (rl w) 0 _ - rl w _) = 2 / (im 0 w r.toNNReal - w r.toNNReal)
    rw [rl_coe]; rfl
  have hF : S07N4.Fwd γ (W - 2) .right b w (im 0 w) := by
    refine ⟨w.continuous, (im 0 w).continuous, ⟨h.zero, im_zero h.zero le_rfl⟩, fun t => ?_, fun t => ?_, fun t => ?_, hV, ?_⟩
    · simp only [Side.sign]; linarith [le_im 0 w t]
    · exact h.path.integrable_gapR (t := t) ENNReal.coe_lt_top (⟨0, Nat.one_pos⟩ : Fin 1)
    · have h1 := h.path.w_eq (t := t) ENNReal.coe_lt_top
      rw [Real.sqrt_sq hγ.le] at h1
      refine h1.trans ?_
      have e1 : (∑ i, ∫ s in (0 : ℝ)..t, (fw (W - 2)).ρL i / ((hatD w).W s.toNNReal - Lib.N6_1.imgL (fw (W - 2)) (hatD w).realDriver i s.toNNReal)) = 0 :=
        Finset.sum_eq_zero fun i _ => (show Fin 0 from i).elim0
      have e2 : (∑ i, ∫ s in (0 : ℝ)..t, (fw (W - 2)).ρR i / ((hatD w).W s.toNNReal - Lib.N6_1.imgR (fw (W - 2)) (hatD w).realDriver i s.toNNReal)) =
          ∫ r in (0 : ℝ)..t, (W - 2) / (w r.toNNReal - im 0 w r.toNNReal) := Fin.sum_univ_one _
      rw [e1, e2, add_zero]
    · exact null_im w fun r hr => ⟨hr.1, (show w r.toNNReal = im 0 w r.toNNReal from hr.2).symm⟩
  have hg : S07N4.gap γ .right w (im 0 w) = (X γ · w) := by
    funext t; simp only [S07N4.gap, X, gap0_apply, Side.sign, one_mul]
  constructor
  · intro t
    have h1 := (hF.bessel hγ).2.2.2.2 t
    have h2 := (bessel hγ W w).2.2.2.2 t
    rw [hg] at h1
    simp only [Side.sign] at h1
    linarith
  · intro t
    have h1 := hF.force_gap hγ t
    rw [hg] at h1
    rw [h1]; simp [Side.sign, JJ]

/-- The sample space of `S15A22E`, read on drivers. -/
theorem exists_run (hγ : 0 < γ) (hW : 0 < W) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (B : ℝ≥0 → Ω → ℝ)
    (D : Ω → Dr), IsBrownianReal B P ∧ Measurable D ∧ P.map D = mu γ W ∧ ∀ᵐ ω ∂P, Smp (γ ^ 2) (W - 2) (D ω) (B · ω) := by
  obtain ⟨Ω, mΩ, P, hP, 𝓕, -, B, Y, D, hB, -, hY, hYm, hD, -, hae⟩ := run (k := γ ^ 2) (r := W - 2) (sq_pos hγ) (by linarith)
  have hDm : Measurable D := ContinuousMap.measurable_iff_eval.2 fun t => (hD t).mono (𝓕.le t) le_rfl
  refine ⟨Ω, mΩ, P, hP, B, D, hB.1, hDm, ?_, hae.mono fun ω h => h.2.2.2.2.2⟩
  have e : D =ᵐ[P] drv ∘ Y := hae.mono fun ω h => h.2.2.2.2.1
  rw [Measure.map_congr e, ← Measure.map_map measurable_drv hY, hYm]; rfl

/-- **`BB` is a Brownian motion.** -/
theorem brown (hγ : 0 < γ) (hW : 0 < W) : IsBrownianReal (BB γ W) (mu γ W) := by
  obtain ⟨Ω, mΩ, P, hP, B, D, hB, hD, hDm, hS⟩ := exists_run hγ hW
  have h1 : IsPreBrownianReal (fun t ω => BB γ W t (D ω)) P := hB.neg.toIsPreBrownianReal.congr fun t => by
    filter_upwards [hS] with ω h
    rw [(smp_facts hγ h).1 t]; rfl
  have hm : ∀ I : Finset ℝ≥0, Measurable fun w : Dr => I.restrict (BB γ W · w) := fun I => measurable_pi_iff.2 fun i => measurable_BB γ W i
  refine { hasLaw := fun I => ⟨(hm I).aemeasurable, ?_⟩, cont := ae_of_all _ (continuous_BB γ W) }
  rw [← hDm, Measure.map_map (hm I) hD]
  exact (h1.hasLaw I).map_eq

/-- Almost surely `V = (2/γ) ∫ 1/X`. -/
theorem ae_force (hγ : 0 < γ) (hW : 0 < W) : ∀ᵐ w ∂mu γ W, w 0 = 0 ∧ ∀ t, im 0 w t = 2 / γ * JJ γ t w := by
  obtain ⟨Ω, mΩ, P, hP, B, D, hB, hD, hDm, hS⟩ := exists_run hγ hW
  have h : ∀ t : ℝ≥0, ∀ᵐ w ∂mu γ W, im 0 w t = 2 / γ * JJ γ t w := fun t => by
    rw [← hDm]
    refine (ae_map_iff hD.aemeasurable (measurableSet_eq_fun (measurable_im_fix 0 t) ((measurable_JJ γ t).const_mul _))).2 ?_
    filter_upwards [hS] with ω h using (smp_facts hγ h).2 t
  have h0 : ∀ᵐ w ∂mu γ W, w 0 = 0 := by
    rw [← hDm]
    refine (ae_map_iff hD.aemeasurable (measurable_ev 0 (measurableSet_singleton 0))).2 ?_
    filter_upwards [hS] with ω h using h.zero
  filter_upwards [h0, ae_all_iff.2 fun m => h (TopologicalSpace.denseSeq ℝ≥0 m)] with w h0 h1
  refine ⟨h0, fun t => congrFun (Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) (im 0 w).continuous
    (continuous_const.mul (continuous_JJ γ w)) ?_) t⟩
  rintro _ ⟨m, rfl⟩
  exact h1 m

/-! ## The filtration -/

/-- The augmented filtration of `BB`. -/
def FF (γ W : ℝ) : Filtration ℝ≥0 (inferInstance : MeasurableSpace Dr) := Lev.augFilt (BB γ W) (mu γ W)

theorem incr (hγ : 0 < γ) (hW : 0 < W) : Lev.IsIncrFilt (FF γ W) (BB γ W) (mu γ W) :=
  have := prob_mu hγ W
  S07N4.isIncrFilt_aug (brown hγ hW).toIsPreBrownianReal (measurable_BB γ W)

/-- A Borel function almost surely equal to an adapted one is adapted. -/
theorem adapted_of_ae {E : Type*} [MeasurableSpace E] {f g : Dr → E} (hf : Measurable f) (hg : Measurable[FF γ W t] g) (h : f =ᵐ[mu γ W] g) :
    Measurable[FF γ W t] f := fun A hA => by
  obtain ⟨-, B, hB, e⟩ := hg hA
  refine ⟨hf hA, B, hB, EventuallyEq.trans ?_ e⟩
  exact h.preimage A

theorem X_adapted (hγ : 0 < γ) (hW : 0 < W) (t : ℝ≥0) : Measurable[FF γ W t] (X γ t) := by
  have := prob_mu hγ W
  have ha : 0 < W / γ ^ 2 := by positivity
  refine adapted_of_ae (g := InteractingSLE.Bessel.besselProc (W / γ ^ 2) 0 (BB γ W) t) (measurable_X γ t) (InteractingSLE.Bessel.besselProc_measurable (FF γ W) (incr hγ hW).adapted (continuous_BB γ W) ha t) ?_
  exact (InteractingSLE.Bessel.ae_eq_besselProc_of_isBesselPath (brown hγ hW).toIsPreBrownianReal (continuous_BB γ W) (measurable_BB γ W) ha le_rfl
    (ae_of_all _ (bessel hγ W))).mono fun w h => h t

theorem ev_adapted (hγ : 0 < γ) (hW : 0 < W) (t : ℝ≥0) : Measurable[FF γ W t] fun w : Dr => w t := by
  have hJ : Measurable[FF γ W t] (JJ γ t) := @S07N4.measurable_primitive Dr (FF γ W t) (X γ) t
    (fun s hs => (X_adapted hγ hW s).mono ((FF γ W).mono hs) le_rfl) (continuous_X γ)
  refine adapted_of_ae (measurable_ev t) ((hJ.const_mul (2 / γ)).sub ((X_adapted hγ hW t).const_mul γ)) ?_
  filter_upwards [ae_force hγ hW] with w h
  have h1 := h.2 t
  show w t = 2 / γ * JJ γ t w - γ * X γ t w
  rw [← h1, X, gap0_apply]; field_simp; ring

end MoT.S15A1
