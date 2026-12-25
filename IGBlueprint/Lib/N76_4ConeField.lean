import IGBlueprint.Lib.N76_4ConeRad
import IGBlueprint.Lib.N76_4ConePositive
import IGBlueprint.S76WeldingData
import IGBlueprint.Lib.N34_2_WholeRegular
import IGBlueprint.Lib.N4_7Reg
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N59_2FinSob
import QuantumZipper.Proofs.GFF.K3.GreenLower3

/-!
A thin cone exists: take a whole-plane field, remove its radial part, and add the radial function
given by a drifted Brownian motion on one side and a positive-drift process on the other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real ContDiff Distributions

namespace IGBlueprint.Lib.N76_4Cone

open IGBlueprint LQGMetric

/-! ### The field without its radial part -/

def lat (h : DistC) : DistC :=
  let k : DistC := h.comp testRad
  h - k

lemma lat_apply (h : DistC) (φ : TestC) : lat h φ = h φ - h (testRad φ) := rfl

lemma measurable_lat : Measurable lat :=
  measurable_distOn_iff.2 fun φ => by
    simp_rw [lat_apply]
    exact (measurable_distOn_apply φ).sub (measurable_distOn_apply _)

/-! ### The axis of the cone -/

lemma coneAxis_continuous_iff (b x : C(ℝ≥0, ℝ)) (m : ℝ) :
    Continuous (fun t : ℝ => if 0 ≤ t then b t.toNNReal - m * t else x (-t).toNNReal)
      ↔ b 0 = x 0 := by
  have h1 : Continuous fun t : ℝ => b t.toNNReal - m * t :=
    (b.continuous.comp continuous_real_toNNReal).sub (continuous_const.mul continuous_id)
  have h2 : Continuous fun t : ℝ => x (-t).toNNReal :=
    x.continuous.comp (continuous_real_toNNReal.comp continuous_neg)
  constructor
  · intro h
    have e1 : Tendsto (fun t : ℝ => if 0 ≤ t then b t.toNNReal - m * t else x (-t).toNNReal)
        (𝓝[<] 0) (𝓝 (b 0)) := by
      have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
      simpa using this
    have e2 : Tendsto (fun t : ℝ => x (-t).toNNReal) (𝓝[<] 0) (𝓝 (x 0)) := by
      have := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
      simpa using this
    refine tendsto_nhds_unique (e1.congr' ?_) e2
    refine eventually_nhdsWithin_of_forall fun t (ht : t < 0) => ?_
    exact if_neg (not_le.2 ht)
  · intro h
    refine continuous_if_le continuous_const continuous_id h1.continuousOn h2.continuousOn ?_
    intro t ht
    have ht0 : t = 0 := ht.symm
    subst ht0
    simpa using h

lemma coneAxis_apply (b x : C(ℝ≥0, ℝ)) (m t : ℝ) :
    coneAxis b x m t = if b 0 = x 0 then
      (if 0 ≤ t then b t.toNNReal - m * t else x (-t).toNNReal) else 0 := by
  unfold coneAxis
  by_cases h : b 0 = x 0
  · rw [dif_pos ((coneAxis_continuous_iff b x m).2 h), if_pos h]
    rfl
  · rw [dif_neg (fun hc => h ((coneAxis_continuous_iff b x m).1 hc)), if_neg h]
    rfl

def axis (m : ℝ) (p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) : C(ℝ, ℝ) := coneAxis p.1 p.2 m

lemma measurable_axis (m : ℝ) : Measurable (axis m) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  simp only [axis, coneAxis_apply]
  refine Measurable.ite (measurableSet_eq_fun ?_ ?_) ?_ measurable_const
  · exact (ContinuousMap.measurable_eval 0).comp measurable_fst
  · exact (ContinuousMap.measurable_eval 0).comp measurable_snd
  split_ifs
  · exact ((ContinuousMap.measurable_eval _).comp measurable_fst).sub_const _
  · exact (ContinuousMap.measurable_eval _).comp measurable_snd

lemma abs_coneAxis_le (b x : C(ℝ≥0, ℝ)) (m t : ℝ) :
    |coneAxis b x m t| ≤ |m| * |t| + |b t.toNNReal| + |x (-t).toNNReal| := by
  have h0 : (0 : ℝ) ≤ |m| * |t| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [coneAxis_apply]
  split_ifs
  · have := abs_sub (b t.toNNReal) (m * t)
    rw [abs_mul] at this
    linarith [abs_nonneg (x (-t).toNNReal)]
  · linarith [abs_nonneg (b t.toNNReal)]
  · rw [abs_zero]
    positivity

/-! ### The radial function -/

def fa (Q : ℝ) (a : C(ℝ, ℝ)) (y : ℂ) : ℝ := -Q * Real.log ‖y‖ + a (-Real.log ‖y‖)

def fd (Q : ℝ) (a : C(ℝ, ℝ)) : DistC := Distribution.ofFun ⊤ (fa Q a) volume ⊤

lemma measurable_fa_uncurry (Q : ℝ) :
    Measurable fun p : C(ℝ, ℝ) × ℂ => fa Q p.1 p.2 := by
  have hl : Measurable fun p : C(ℝ, ℝ) × ℂ => Real.log ‖p.2‖ :=
    Real.measurable_log.comp measurable_snd.norm
  have he : Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 p.2 :=
    (continuous_eval (F := C(ℝ, ℝ))).measurable
  exact (hl.const_mul (-Q)).add (he.comp (measurable_fst.prodMk hl.neg))

lemma measurable_fa (Q : ℝ) (a : C(ℝ, ℝ)) : Measurable (fa Q a) :=
  (measurable_fa_uncurry Q).comp (measurable_const.prodMk measurable_id)

lemma locInt_iff (Q : ℝ) (a : C(ℝ, ℝ)) :
    LocallyIntegrable (fa Q a) volume ↔
      ∀ n : ℕ, ∫⁻ y in Metric.closedBall (0 : ℂ) n, ‖fa Q a y‖ₑ < ⊤ := by
  constructor
  · intro h n
    exact (h.integrableOn_isCompact (isCompact_closedBall _ _)).hasFiniteIntegral
  · intro h
    refine (locallyIntegrable_iff).2 fun K hK => ?_
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge R
    refine IntegrableOn.mono_set ?_ (hR.trans (Metric.closedBall_subset_closedBall hn))
    exact ⟨(measurable_fa Q a).aestronglyMeasurable, h n⟩

lemma measurableSet_locInt (Q : ℝ) :
    MeasurableSet {a : C(ℝ, ℝ) | LocallyIntegrable (fa Q a) volume} := by
  simp only [locInt_iff, ofPred_forall]
  refine MeasurableSet.iInter fun n => measurableSet_lt ?_ measurable_const
  exact Measurable.lintegral_prod_right' (measurable_fa_uncurry Q).enorm

lemma fd_apply {Q : ℝ} {a : C(ℝ, ℝ)} (h : LocallyIntegrable (fa Q a) volume) (φ : TestC) :
    fd Q a φ = ∫ y, φ y * fa Q a y := by
  have : LocallyIntegrableOn (fa Q a) ((⊤ : Opens ℂ) : Set ℂ) volume := h.locallyIntegrableOn _
  unfold fd
  rw [Distribution.ofFun_apply this]
  rfl

lemma measurable_fd (Q : ℝ) : Measurable (fd Q) := by
  classical
  refine measurable_distOn_iff.2 fun φ => ?_
  have e : (fun a => fd Q a φ) = fun a =>
      if LocallyIntegrable (fa Q a) volume then ∫ y, φ y * fa Q a y else 0 := by
    funext a
    split_ifs with h
    · exact fd_apply h φ
    · have : ¬ LocallyIntegrableOn (fa Q a) ((⊤ : Opens ℂ) : Set ℂ) volume := fun h' =>
        h (locallyIntegrableOn_univ.1 (by simpa using h'))
      unfold fd
      rw [Distribution.ofFun_eq_zero this]
      rfl
  rw [e]
  refine Measurable.ite (measurableSet_locInt Q) ?_ measurable_const
  have hm : Measurable fun p : C(ℝ, ℝ) × ℂ => φ p.2 * fa Q p.1 p.2 :=
    (φ.continuous.measurable.comp measurable_snd).mul (measurable_fa_uncurry Q)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-! ### Local integrability, for almost every Brownian path -/

lemma locInt_log : LocallyIntegrable (fun v : ℂ => Real.log ‖v‖) volume :=
  QuantumZipper.K3.locallyIntegrable_log_norm

lemma lint_abs_le (t : ℝ≥0) : ∫⁻ b, ‖b t‖ₑ ∂wm ≤ ENNReal.ofReal (1 + t) := by
  have hl : HasLaw (fun b : C(ℝ≥0, ℝ) => b t) (gaussianReal 0 t) wm := wm_pre.hasLaw_eval t
  have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 t) := memLp_id_gaussianReal' _ (by norm_num)
  have h3 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 t) := h2.integrable_sq
  have hi : Integrable (fun x : ℝ => 1 + x ^ 2) (gaussianReal 0 t) := (integrable_const 1).add h3
  have hv : ∫ x, x ^ 2 ∂(gaussianReal 0 t) = t := by
    have := variance_of_integral_eq_zero (μ := gaussianReal 0 t) (X := id)
      aemeasurable_id (by simp)
    simpa [variance_id_gaussianReal] using this.symm
  calc ∫⁻ b, ‖b t‖ₑ ∂wm = ∫⁻ x, ‖x‖ₑ ∂(gaussianReal 0 t) := by
        rw [← hl.map_eq, lintegral_map measurable_enorm (ContinuousMap.measurable_eval t)]
    _ ≤ ∫⁻ x, ENNReal.ofReal (1 + x ^ 2) ∂(gaussianReal 0 t) := by
        refine lintegral_mono fun x => ?_
        rw [Real.enorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_nonneg (|x| - 1), sq_abs x, abs_nonneg x]
    _ = ENNReal.ofReal (1 + t) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity),
          integral_add (integrable_const 1) h3, hv]
        simp

lemma ae_bm_ball : ∀ᵐ b ∂wm, ∀ n : ℕ,
    ∫⁻ y in Metric.closedBall (0 : ℂ) n, ‖b (-Real.log ‖y‖).toNNReal‖ₑ < ⊤ := by
  refine ae_all_iff.2 fun n => ?_
  have hm : Measurable fun p : C(ℝ≥0, ℝ) × ℂ => ‖p.1 (-Real.log ‖p.2‖).toNNReal‖ₑ := by
    have he : Measurable fun p : C(ℝ≥0, ℝ) × ℝ≥0 => p.1 p.2 :=
      (continuous_eval (F := C(ℝ≥0, ℝ))).measurable
    exact (he.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp
      (Real.measurable_log.comp measurable_snd.norm).neg))).enorm
  have hm1 : Measurable fun b : C(ℝ≥0, ℝ) =>
      ∫⁻ y in Metric.closedBall (0 : ℂ) n, ‖b (-Real.log ‖y‖).toNNReal‖ₑ :=
    Measurable.lintegral_prod_right' hm
  refine ae_lt_top hm1 (ne_of_lt ?_)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hi : IntegrableOn (fun y : ℂ => 1 + |Real.log ‖y‖|) (Metric.closedBall (0 : ℂ) n) :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).add
      (locInt_log.integrableOn_isCompact (isCompact_closedBall _ _)).abs
  refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hi.lintegral_lt_top
  refine (lint_abs_le _).trans (ENNReal.ofReal_le_ofReal ?_)
  have : (((-Real.log ‖y‖).toNNReal : ℝ≥0) : ℝ) ≤ |Real.log ‖y‖| := by
    rw [Real.coe_toNNReal']
    exact max_le (neg_le_abs _) (abs_nonneg _)
  linarith

lemma ae_locInt (Q m : ℝ) (x : C(ℝ≥0, ℝ)) : ∀ᵐ b ∂wm,
    LocallyIntegrable (fa Q (coneAxis b x m)) volume := by
  filter_upwards [ae_bm_ball] with b hb
  refine (locInt_iff _ _).2 fun n => ?_
  set B : Set ℂ := Metric.closedBall 0 n
  have hcx : Continuous fun y : ℂ => |x (Real.log (max ‖y‖ 1)).toNNReal| := by
    refine (x.continuous.comp (continuous_real_toNNReal.comp ?_)).abs
    exact (continuous_norm.max continuous_const).log fun y =>
      (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
  have h1 : IntegrableOn (fun y : ℂ => (|Q| + |m|) * |Real.log ‖y‖|
      + |x (Real.log (max ‖y‖ 1)).toNNReal|) B :=
    (((locInt_log.integrableOn_isCompact (isCompact_closedBall _ _)).abs).const_mul _).add
      (hcx.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have hxeq : ∀ y : ℂ, (Real.log ‖y‖).toNNReal = (Real.log (max ‖y‖ 1)).toNNReal := by
    intro y
    rcases le_total 1 ‖y‖ with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, Real.log_one, Real.toNNReal_zero,
        Real.toNNReal_of_nonpos (Real.log_nonpos (norm_nonneg _) h)]
  have hbound : ∀ y, ‖fa Q (coneAxis b x m) y‖ₑ ≤
      ENNReal.ofReal ((|Q| + |m|) * |Real.log ‖y‖| + |x (Real.log (max ‖y‖ 1)).toNNReal|)
        + ‖b (-Real.log ‖y‖).toNNReal‖ₑ := by
    intro y
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := abs_coneAxis_le b x m (-Real.log ‖y‖)
    rw [neg_neg, abs_neg, hxeq] at h2
    have h3 := abs_add_le (-Q * Real.log ‖y‖) (coneAxis b x m (-Real.log ‖y‖))
    rw [abs_mul, abs_neg] at h3
    unfold fa
    linarith
  refine lt_of_le_of_lt (lintegral_mono hbound) ?_
  have hm : AEMeasurable (fun y : ℂ => ENNReal.ofReal ((|Q| + |m|) * |Real.log ‖y‖|
      + |x (Real.log (max ‖y‖ 1)).toNNReal|)) (volume.restrict B) :=
    h1.aemeasurable.ennreal_ofReal
  rw [lintegral_add_left' hm]
  exact ENNReal.add_lt_top.2 ⟨h1.lintegral_lt_top, hb n⟩

/-! ### The logarithmic potential and the radial average -/

def pot (g : ℂ → ℝ) (x : ℂ) : ℝ := ∫ y, Real.log ‖x - y‖ * g y

lemma int_pot {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) (x : ℂ) :
    Integrable fun y => Real.log ‖x - y‖ * g y := by
  have h : Integrable (fun u : ℂ => Real.log ‖u‖ * g (x - u)) := by
    have := locInt_log.integrable_smul_right_of_hasCompactSupport
      (g := fun u => g (x - u)) (hg.comp (continuous_const.sub continuous_id))
      (hs.comp_homeomorph (Homeomorph.subLeft x))
    simpa [smul_eq_mul] using this
  have := h.comp_sub_left x
  simpa using this

lemma pot_eq_conv (g : ℂ → ℝ) (x : ℂ) :
    pot g x = ∫ u, Real.log ‖u‖ * g (x - u) := by
  unfold pot
  rw [← integral_sub_left_eq_self (fun u => Real.log ‖u‖ * g (x - u)) volume x]
  simp

lemma cont_pot {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) : Continuous (pot g) := by
  have h := hs.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) (μ := volume) locInt_log hg
  have e : pot g = convolution (fun v : ℂ => Real.log ‖v‖) g (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext x
    rw [pot_eq_conv, convolution_def]
    rfl
  rw [e]; exact h

lemma int_prod_log {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g)
    {c : ℝ → ℂ} (hc : Continuous c) :
    Integrable (fun p : ℝ × ℂ => Real.log ‖c p.1 - p.2‖ * g p.2)
      ((volume.restrict (Icc (-π) π)).prod volume) := by
  have hm : Measurable fun p : ℝ × ℂ => Real.log ‖c p.1 - p.2‖ * g p.2 :=
    (Real.measurable_log.comp ((hc.comp continuous_fst).sub continuous_snd).norm.measurable).mul
      (hg.comp continuous_snd).measurable
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨Eventually.of_forall fun θ => int_pot hg hs (c θ), ?_⟩
  have hga : Continuous fun y => |g y| := hg.abs
  have hgs : HasCompactSupport fun y => |g y| := hs.comp_left abs_zero
  have hl : LocallyIntegrable (fun v : ℂ => |Real.log ‖v‖|) volume := by
    refine (locallyIntegrable_iff).2 fun K hK => ?_
    exact (locInt_log.integrableOn_isCompact hK).abs
  have h := hgs.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hl hga
  have e : ∀ θ, (∫ y, ‖Real.log ‖c θ - y‖ * g y‖)
      = convolution (fun v : ℂ => |Real.log ‖v‖|) (fun y => |g y|)
          (ContinuousLinearMap.mul ℝ ℝ) volume (c θ) := by
    intro θ
    rw [convolution_def]
    rw [← integral_sub_left_eq_self
      (fun u => (ContinuousLinearMap.mul ℝ ℝ) |Real.log ‖u‖| |g (c θ - u)|) volume (c θ)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [Real.norm_eq_abs, abs_mul]
  simp_rw [e]
  exact (h.comp hc).continuousOn.integrableOn_compact isCompact_Icc

lemma continuous_rot_left (z : ℂ) : Continuous fun θ => rot θ z := by unfold rot; fun_prop

lemma norm_rot_sub (θ : ℝ) (x y : ℂ) : ‖x - rot (-θ) y‖ = ‖rot θ x - y‖ := by
  have h : rot θ x - y = Complex.exp (θ * Complex.I) * (x - rot (-θ) y) := by
    unfold rot
    have e : Complex.exp (θ * Complex.I) * Complex.exp ((-θ : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [mul_sub, ← mul_assoc, e, one_mul]
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma circle_log (x y : ℂ) (hx : x ≠ 0) :
    (2 * π)⁻¹ * ∫ θ in Icc (-π) π, Real.log ‖rot θ x - y‖ = Real.log (max ‖x‖ ‖y‖) := by
  have hR : 0 < ‖x‖ := norm_pos_iff.2 hx
  set f : ℂ → ℝ := fun z => Real.log ‖z - y‖ with hf
  set h : ℝ → ℝ := fun t => f (circleMap 0 ‖x‖ t) with hh
  have hper : Function.Periodic h (2 * π) := fun t => by
    simp only [hh, periodic_circleMap 0 ‖x‖ t]
  have hrot : ∀ θ, Real.log ‖rot θ x - y‖ = h (θ + x.arg) := by
    intro θ
    have : rot θ x = circleMap 0 ‖x‖ (θ + x.arg) := by
      unfold rot circleMap
      rw [zero_add]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I x]
      rw [mul_left_comm, ← Complex.exp_add]
      push_cast; ring_nf
    rw [this]
  have hint : ∫ θ in Icc (-π) π, Real.log ‖rot θ x - y‖ = ∫ θ in (0:ℝ)..2 * π, h θ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simp_rw [hrot]
    rw [intervalIntegral.integral_comp_add_right h]
    have := hper.intervalIntegral_add_eq (-π + x.arg) 0
    rw [zero_add] at this
    rw [← this]
    congr 1; ring
  have hca : Real.circleAverage f 0 ‖x‖ = (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, h θ := by
    rw [Real.circleAverage_def, smul_eq_mul]
  rw [hint, ← hca, hf, circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hR.ne',
    zero_sub, norm_neg]
  rcases le_total ‖y‖ ‖x‖ with hle | hle
  · have : Real.posLog (‖x‖⁻¹ * ‖y‖) = 0 := by
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg (by positivity)]
      exact inv_mul_le_one_of_le₀ hle hR.le
    rw [this, add_zero, max_eq_left hle]
  · have h1 : 1 ≤ ‖x‖⁻¹ * ‖y‖ := by
      rw [le_inv_mul_iff₀ hR, mul_one]; exact hle
    have hy : 0 < ‖y‖ := hR.trans_le hle
    rw [Real.posLog_eq_log (by rwa [abs_of_nonneg (by positivity)]),
      Real.log_mul (inv_ne_zero hR.ne') hy.ne', Real.log_inv, max_eq_right hle]
    ring

lemma int_prod_rot {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) (x : ℂ) :
    Integrable (fun p : ℝ × ℂ => Real.log ‖x - p.2‖ * g (rot p.1 p.2))
      ((volume.restrict (Icc (-π) π)).prod volume) := by
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hs
  set K := sat (tsupport g)
  have hK : IsCompact K := isCompact_sat hs.isCompact
  have h1 : Integrable (fun y : ℂ => M * |K.indicator (fun y => Real.log ‖x - y‖) y|) := by
    refine Integrable.const_mul (Integrable.abs ?_) _
    rw [integrable_indicator_iff hK.measurableSet]
    have : LocallyIntegrable (fun y : ℂ => Real.log ‖x - y‖) volume := by
      refine (locallyIntegrable_iff).2 fun L hL => ?_
      obtain ⟨χ, hχ1, -, hχs, -⟩ := exists_continuous_one_zero_of_isCompact hL
        isClosed_empty (disjoint_empty L)
      refine ((int_pot χ.continuous hχs x).integrableOn (s := L)).congr_fun (fun y hy => ?_)
        hL.measurableSet
      show Real.log ‖x - y‖ * χ y = _
      rw [hχ1 hy, Pi.one_apply, mul_one]
    exact this.integrableOn_isCompact hK
  refine Integrable.mono' (h1.comp_snd _) ?_ ?_
  · exact ((Real.measurable_log.comp (continuous_const.sub continuous_snd).norm.measurable).mul
      (hg.comp cont_rot).measurable).aestronglyMeasurable
  · have : ∀ᵐ p : ℝ × ℂ ∂((volume.restrict (Icc (-π) π)).prod volume), p.1 ∈ Icc (-π) π :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [this] with p hp
    rw [norm_mul]
    by_cases h : p.2 ∈ K
    · rw [indicator_of_mem h, ← Real.norm_eq_abs, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    · have : g (rot p.1 p.2) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' => h (mem_sat_of hp h')
      rw [this, norm_zero, mul_zero]
      exact mul_nonneg ((norm_nonneg _).trans (hM 0)) (abs_nonneg _)

/-- The potential of the radial average is the rotational average of the potential. -/
lemma pot_rad {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) (x : ℂ) :
    pot (rad g) x = (2 * π)⁻¹ * ∫ θ in Icc (-π) π, pot g (rot θ x) := by
  have h1 : pot (rad g) x
      = (2 * π)⁻¹ * ∫ y, ∫ θ in Icc (-π) π, Real.log ‖x - y‖ * g (rot θ y) := by
    unfold pot rad avg turned
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [integral_const_mul]; ring
  rw [h1, ← integral_integral_swap (f := fun θ y => Real.log ‖x - y‖ * g (rot θ y))
    (int_prod_rot hg hs x)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  dsimp only
  unfold pot
  rw [← integral_rot θ (fun y => Real.log ‖rot θ x - y‖ * g y)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← norm_rot_sub θ x (rot θ y), rot_neg_rot]

lemma pot_rad_eq {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) {x : ℂ} (hx : x ≠ 0) :
    pot (rad g) x = ∫ y, Real.log (max ‖x‖ ‖y‖) * g y := by
  rw [pot_rad hg hs]
  unfold pot
  have hi : Integrable (Function.uncurry fun θ y => Real.log ‖rot θ x - y‖ * g y)
      ((volume.restrict (Icc (-π) π)).prod volume) := int_prod_log (c := fun θ => rot θ x) hg hs (continuous_rot_left x)
  rw [integral_integral_swap hi, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [integral_mul_const, ← mul_assoc, circle_log x y hx]

lemma rot_rot (α β : ℝ) (z : ℂ) : rot α (rot β z) = rot (α + β) z := by
  unfold rot
  rw [← mul_assoc, ← Complex.exp_add]
  push_cast; ring_nf

lemma pot_rad_rot {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) (α : ℝ) (x : ℂ) :
    pot (rad g) (rot α x) = pot (rad g) x := by
  by_cases hx : x = 0
  · simp [hx, rot]
  have hx' : rot α x ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_rot, norm_ne_zero_iff]; exact hx
  rw [pot_rad_eq hg hs hx, pot_rad_eq hg hs hx', norm_rot]

/-- The radial average is orthogonal to the difference of the potentials. -/
lemma int_rad_pot {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) (hrs : HasCompactSupport (rad g))
    (hrc : Continuous (rad g)) :
    ∫ x, rad g x * (pot g x - pot (rad g) x) = 0 := by
  set k : ℂ → ℝ := fun x => pot g x - pot (rad g) x with hk
  have hkc : Continuous k := (cont_pot hg hs).sub (cont_pot hrc hrs)
  have hflip : ∀ w, ∫ θ in Icc (-π) π, k (rot (-θ) w) = 0 := by
    intro w
    have hneg : ∫ θ in Icc (-π) π, k (rot (-θ) w) = ∫ θ in Icc (-π) π, k (rot θ w) := by
      have hpi : -π ≤ π := by linarith [Real.pi_pos]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi,
        intervalIntegral.integral_comp_neg (fun θ => k (rot θ w)), neg_neg]
    rw [hneg]
    have hi1 : IntegrableOn (fun θ => pot g (rot θ w)) (Icc (-π) π) :=
      ((cont_pot hg hs).comp (continuous_rot_left w)).continuousOn.integrableOn_compact isCompact_Icc
    have hi2 : IntegrableOn (fun _ : ℝ => pot (rad g) w) (Icc (-π) π) :=
      integrableOn_const (by simp)
    have e : (fun θ => k (rot θ w)) = fun θ => pot g (rot θ w) - pot (rad g) w := by
      funext θ; simp only [hk, pot_rad_rot hg hs]
    rw [e, integral_sub hi1 hi2]
    have hv : ∫ _ in Icc (-π) π, pot (rad g) w = (2 * π) * pot (rad g) w := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    rw [hv, pot_rad hg hs w]
    have : (2 * π) ≠ 0 := by positivity
    field_simp
    ring
  have h := integral_rad_mul hg hs (g := fun z => (k z : ℂ)) (Complex.continuous_ofReal.comp hkc)
  have hL : ∫ z, (rad g z : ℂ) * (k z : ℂ) = ((∫ z, rad g z * k z : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun z => by push_cast; rfl)
  have hR : ∫ θ in Icc (-π) π, ∫ w, (g w : ℂ) * (k (rot (-θ) w) : ℂ) = 0 := by
    have hint : Integrable (fun p : ℝ × ℂ => (g p.2 : ℂ) * (k (rot (-p.1) p.2) : ℂ))
        ((volume.restrict (Icc (-π) π)).prod volume) := by
      have hc : Continuous fun p : ℝ × ℂ => (g p.2 : ℂ) * (k (rot (-p.1) p.2) : ℂ) :=
        (Complex.continuous_ofReal.comp (hg.comp continuous_snd)).mul
          (Complex.continuous_ofReal.comp (hkc.comp (cont_rot.comp
            (continuous_fst.neg.prodMk continuous_snd))))
      have : (volume.restrict (Icc (-π) π)).prod (volume : Measure ℂ)
          = (volume.prod volume).restrict (Icc (-π) π ×ˢ univ) := by
        rw [← Measure.restrict_univ (μ := (volume : Measure ℂ)), Measure.prod_restrict,
          Measure.restrict_univ]
      rw [this]
      refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc (-π) π ×ˢ tsupport g)
        (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod hs.isCompact))
        (measurableSet_Icc.prod MeasurableSet.univ) fun p hp => ?_
      have : p.2 ∉ tsupport g := fun h => hp.2 ⟨hp.1.1, h⟩
      rw [image_eq_zero_of_notMem_tsupport this, Complex.ofReal_zero, zero_mul]
    rw [integral_integral_swap (f := fun θ w => (g w : ℂ) * (k (rot (-θ) w) : ℂ)) hint]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [integral_const_mul, integral_complex_ofReal, hflip w, Complex.ofReal_zero, mul_zero]
    rfl
  rw [hL, hR, mul_zero] at h
  exact_mod_cast h

/-- The covariance of the field without its radial part. -/
lemma logCov_lat (ψ : TestC) :
    logCov (⇑(ψ - testRad ψ)) (⇑(ψ - testRad ψ))
      = ∫ x, ψ x * ∫ y, (Real.log (max ‖x‖ ‖y‖) - Real.log ‖x - y‖) * ψ y := by
  set g : ℂ → ℝ := ⇑ψ with hgd
  have hg : Continuous g := ψ.continuous
  have hs : HasCompactSupport g := ψ.hasCompactSupport
  have hrc : Continuous (rad g) := (testRad ψ).continuous
  have hrs : HasCompactSupport (rad g) := (testRad ψ).hasCompactSupport
  set k : ℂ → ℝ := fun x => pot g x - pot (rad g) x with hk
  have hkc : Continuous k := (cont_pot hg hs).sub (cont_pot hrc hrs)
  have e0 : ⇑(ψ - testRad ψ : TestC) = fun x => g x - rad g x := rfl
  have h1 : logCov (⇑(ψ - testRad ψ)) (⇑(ψ - testRad ψ))
      = ∫ x, -((g x - rad g x) * k x) := by
    unfold logCov
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [e0]
    have : k x = ∫ y, Real.log ‖x - y‖ * (g y - rad g y) := by
      simp only [hk, pot]
      rw [← integral_sub (int_pot hg hs x) (int_pot hrc hrs x)]
      exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; ring)
    rw [this, ← integral_const_mul, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; ring)
  have i1 : Integrable fun x => g x * k x :=
    (hg.mul hkc).integrable_of_hasCompactSupport hs.mul_right
  have i2 : Integrable fun x => rad g x * k x :=
    (hrc.mul hkc).integrable_of_hasCompactSupport hrs.mul_right
  have h2 : ∫ x, -((g x - rad g x) * k x) = -∫ x, g x * k x := by
    rw [integral_neg]
    have : (fun x => (g x - rad g x) * k x) = fun x => g x * k x - rad g x * k x := by
      funext x; ring
    rw [this, integral_sub i1 i2, int_rad_pot hg hs hrs hrc, sub_zero]
  rw [h1, h2, ← integral_neg]
  have h0 : ∀ᵐ x : ℂ, x ≠ 0 := by
    simp [ae_iff]
  refine integral_congr_ae ?_
  filter_upwards [h0] with x hx
  have im : Integrable fun y => Real.log (max ‖x‖ ‖y‖) * g y := by
    have hc : Continuous fun y : ℂ => Real.log (max ‖x‖ ‖y‖) :=
      (continuous_const.max continuous_norm).log fun y =>
        (lt_of_lt_of_le (norm_pos_iff.2 hx) (le_max_left _ _)).ne'
    exact (hc.mul hg).integrable_of_hasCompactSupport hs.mul_left
  have : -k x = ∫ y, (Real.log (max ‖x‖ ‖y‖) - Real.log ‖x - y‖) * g y := by
    simp only [hk]
    rw [pot_rad_eq hg hs hx, neg_sub]
    unfold pot
    rw [← integral_sub im (int_pot hg hs x)]
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; ring)
  rw [← this]; ring

/-! ### The cylinder -/

lemma points_cyl : points cylinderWindow = {z : ℂ | z.im ∈ Ioo 0 fullTurn} := by
  show interior {z : ℂ | z.im ∈ Ioo 0 fullTurn} = _
  exact (isOpen_Ioo.preimage Complex.continuous_im).interior_eq

lemma diff_chart : Differentiable ℂ cylinderChart := by
  unfold cylinderChart; fun_prop

lemma inj_chart : InjOn cylinderChart (points cylinderWindow) := by
  intro z hz w hw h
  rw [points_cyl] at hz hw
  unfold cylinderChart at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hi := congrArg Complex.im hn
  simp at hi
  have h1 : -(2 * π) < w.im - z.im := by
    have := hw.1; have := hz.2; unfold fullTurn at *; linarith
  have h2 : w.im - z.im < 2 * π := by
    have := hw.2; have := hz.1; unfold fullTurn at *; linarith
  have e : w.im - z.im = n * (2 * π) := by linarith
  have hp : (0 : ℝ) < 2 * π := by positivity
  have n0 : n = 0 := by
    have a : (-1 : ℝ) < n := by
      rw [e] at h1; nlinarith
    have b : (n : ℝ) < 1 := by
      rw [e] at h2; nlinarith
    have a' : (-1 : ℤ) < n := by exact_mod_cast a
    have b' : n < 1 := by exact_mod_cast b
    omega
  subst n0
  simp at hn
  exact hn

lemma norm_chart (z : ℂ) : ‖cylinderChart z‖ = Real.exp (-z.re) := by
  unfold cylinderChart; rw [Complex.norm_exp, Complex.neg_re]

lemma fa_chart (Q : ℝ) (a : C(ℝ, ℝ)) (z : ℂ) : fa Q a (cylinderChart z) = Q * z.re + a z.re := by
  unfold fa
  rw [norm_chart, Real.log_exp, neg_neg, neg_mul_neg]

lemma kernel_chart {z w : ℂ} (h : cylinderChart z ≠ cylinderChart w) :
    Real.log (max ‖cylinderChart z‖ ‖cylinderChart w‖)
        - Real.log ‖cylinderChart z - cylinderChart w‖ = lateralKernel fullTurn true z w := by
  have key : ∀ z w : ℂ, cylinderChart z ≠ cylinderChart w → w.re ≤ z.re →
      Real.log (max ‖cylinderChart z‖ ‖cylinderChart w‖)
        - Real.log ‖cylinderChart z - cylinderChart w‖
        = -Real.log ‖1 - (Real.exp (-|z.re - w.re|) : ℂ) * cis (z.im - w.im)‖ := by
    intro z w h hle
    have e : cylinderChart z - cylinderChart w
        = -(cylinderChart w) * (1 - Complex.exp (-(z - w))) := by
      unfold cylinderChart
      have : Complex.exp (-w) * Complex.exp (-(z - w)) = Complex.exp (-z) := by
        rw [← Complex.exp_add]; ring_nf
      rw [neg_mul, mul_sub, mul_one, this]; ring
    have hne : ‖1 - Complex.exp (-(z - w))‖ ≠ 0 := by
      intro h0
      apply h
      rw [norm_eq_zero] at h0
      rw [← sub_eq_zero, e, h0, mul_zero]
    have hn : ‖1 - Complex.exp (-(z - w))‖
        = ‖1 - (Real.exp (-|z.re - w.re|) : ℂ) * cis (z.im - w.im)‖ := by
      rw [← Complex.norm_conj (1 - Complex.exp (-(z - w)))]
      congr 1
      rw [map_sub, map_one, ← Complex.exp_conj]
      congr 1
      rw [abs_of_nonneg (sub_nonneg.2 hle), Complex.ofReal_exp]
      unfold cis
      rw [← Complex.exp_add]
      congr 1
      apply Complex.ext <;> simp <;> ring
    have hmax : max ‖cylinderChart z‖ ‖cylinderChart w‖ = Real.exp (-w.re) := by
      rw [norm_chart, norm_chart]
      exact max_eq_right (Real.exp_le_exp.2 (neg_le_neg hle))
    rw [hmax, e, norm_mul, norm_neg, norm_chart,
      Real.log_mul (Real.exp_pos _).ne' hne, Real.log_exp, hn]
    ring
  have hL : lateralKernel fullTurn true z w
      = -Real.log ‖1 - (Real.exp (-|z.re - w.re|) : ℂ) * cis (z.im - w.im)‖ := by
    unfold lateralKernel
    simp
  rw [hL]
  rcases le_total w.re z.re with hle | hle
  · exact key z w h hle
  rw [max_comm, norm_sub_rev, key w z h.symm hle, abs_sub_comm]
  congr 2
  rw [← Complex.norm_conj]
  congr 1
  rw [map_sub, map_one, map_mul, Complex.conj_ofReal]
  congr 2
  unfold cis
  rw [← Complex.exp_conj]
  congr 1
  apply Complex.ext <;> simp

/-! ### The field on the cylinder -/

lemma eq_of_int {u v : ℂ → ℝ} (hu : Continuous u) (hv : Continuous v) (hus : HasCompactSupport u)
    (hvs : HasCompactSupport v) (h : ∫ y, (u y - v y) * u y = ∫ y, (u y - v y) * v y) : u = v := by
  have hd : Continuous fun y => u y - v y := hu.sub hv
  have hds : HasCompactSupport fun y => u y - v y :=
    HasCompactSupport.intro (hus.isCompact.union hvs.isCompact) fun y hy => by
      rw [mem_union, not_or] at hy
      rw [image_eq_zero_of_notMem_tsupport hy.1, image_eq_zero_of_notMem_tsupport hy.2, sub_zero]
  have h0 : ∫ y, (u y - v y) ^ 2 = 0 := by
    have c1 : Continuous fun y => (u y - v y) * u y := hd.mul hu
    have c2 : Continuous fun y => (u y - v y) * v y := hd.mul hv
    have s1 : HasCompactSupport fun y => (u y - v y) * u y :=
      HasCompactSupport.intro hds.isCompact fun y hy => by
        have h0 : u y - v y = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => u y - v y) hy
        rw [h0, zero_mul]
    have s2 : HasCompactSupport fun y => (u y - v y) * v y :=
      HasCompactSupport.intro hds.isCompact fun y hy => by
        have h0 : u y - v y = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => u y - v y) hy
        rw [h0, zero_mul]
    have i1 : Integrable fun y => (u y - v y) * u y := c1.integrable_of_hasCompactSupport s1
    have i2 : Integrable fun y => (u y - v y) * v y := c2.integrable_of_hasCompactSupport s2
    have e : (fun y => (u y - v y) ^ 2) = fun y => (u y - v y) * u y - (u y - v y) * v y := by
      funext y; ring
    rw [e, integral_sub i1 i2, h, sub_self]
  have c3 : Continuous fun y => (u y - v y) ^ 2 := hd.pow 2
  have s3 : HasCompactSupport fun y => (u y - v y) ^ 2 :=
    HasCompactSupport.intro hds.isCompact fun y hy => by
      have h0 : u y - v y = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => u y - v y) hy
      rw [h0]; ring
  have hi : Integrable fun y => (u y - v y) ^ 2 := c3.integrable_of_hasCompactSupport s3
  have hz : (fun y => (u y - v y) ^ 2) = fun _ => 0 :=
    (Continuous.ae_eq_iff_eq volume c3 continuous_const).1
      ((integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _) hi).1 h0)
  funext y
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun hz y))

lemma exists_pull : ∃ P : Test cylinderWindow → TestC,
    (∀ (a : ℂ → ℝ) (φ : Test cylinderWindow),
      ∫ y, a y * P φ y = ∫ z, a (cylinderChart z) * φ z) ∧
    (∀ (b : ℂ → ℝ), ContinuousOn b (points cylinderWindow) →
      ∀ (h : DistC) (φ : Test cylinderWindow),
        pullAdd cylinderWindow cylinderChart b h φ = h (P φ) + ∫ z, b z * φ z) := by
  have hrule : ∀ b : ℂ → ℝ, ContinuousOn b (points cylinderWindow) → _ := fun b hb =>
    N4_6FieldCompose.pullAdd_rule (U := ⊤) (V := cylinderWindow) (f := cylinderChart) (b := b)
      diff_chart.differentiableOn inj_chart (fun _ _ => trivial) hb
  obtain ⟨P, -, -, hP, -⟩ := hrule (fun _ => 0) continuousOn_const
  refine ⟨P, hP, fun b hb h φ => ?_⟩
  obtain ⟨P', -, hf, hP', -⟩ := hrule b hb
  have : P' φ = P φ := DFunLike.coe_injective
    (eq_of_int (P' φ).continuous (P φ).continuous (P' φ).hasCompactSupport (P φ).hasCompactSupport
      (by rw [hP' (fun y => P' φ y - P φ y) φ, hP (fun y => P' φ y - P φ y) φ]))
  rw [hf, this]

/-! ### The Sobolev condition -/

lemma sob_add_le {a b : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (has : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hbs : HasCompactSupport b) {s : ℝ} (hs : 0 ≤ s) :
    IGBlueprint.sobolevSq s (fun x => a x + b x)
      ≤ 2 * IGBlueprint.sobolevSq s a + 2 * IGBlueprint.sobolevSq s b := by
  have hab : ContDiff ℝ ∞ fun x => a x + b x := ha.add hb
  have habs : HasCompactSupport fun x => a x + b x := has.add hbs
  have e : ∀ c : ℂ → ℝ, IGBlueprint.sobolevSq s c
      = ∫ ξ : ℂ, (1 + ‖ξ‖ ^ 2) ^ s * ‖ft c ξ‖ ^ 2 := fun c => rfl
  rw [e, e, e, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((int_sob ha has hs).const_mul 2) ((int_sob hb hbs hs).const_mul 2)]
  refine integral_mono (int_sob hab habs hs)
    (((int_sob ha has hs).const_mul 2).add ((int_sob hb hbs hs).const_mul 2)) fun ξ => ?_
  have hft : ft (fun x => a x + b x) ξ = ft a ξ + ft b ξ := by
    have hc : Continuous fun z : ℂ => cis (-(ξ.re * z.re + ξ.im * z.im)) := by
      unfold cis; fun_prop
    have i : ∀ c : ℂ → ℝ, Continuous c → HasCompactSupport c →
        Integrable fun z : ℂ => (c z : ℂ) * cis (-(ξ.re * z.re + ξ.im * z.im)) := by
      intro c hcc hcs
      exact ((Complex.continuous_ofReal.comp hcc).mul hc).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_right (hcs.comp_left (g := Complex.ofReal) Complex.ofReal_zero))
    unfold ft
    rw [← integral_add (i a ha.continuous has) (i b hb.continuous hbs)]
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; push_cast; ring)
  have hw : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ s := Real.rpow_nonneg (by positivity) _
  have hn : ‖ft a ξ + ft b ξ‖ ^ 2 ≤ 2 * ‖ft a ξ‖ ^ 2 + 2 * ‖ft b ξ‖ ^ 2 := by
    have h1 := norm_add_le (ft a ξ) (ft b ξ)
    nlinarith [norm_nonneg (ft a ξ + ft b ξ), sq_nonneg (‖ft a ξ‖ - ‖ft b ξ‖),
      norm_nonneg (ft a ξ), norm_nonneg (ft b ξ)]
  dsimp only
  rw [hft]
  nlinarith [mul_le_mul_of_nonneg_left hn hw]

/-- On a compact set the Sobolev norm of order `1/8` is bounded by four sup norms. -/
lemma sob_le_norms (K : Compacts ℂ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ χ : 𝓓^{⊤}_{K}(ℂ, ℝ),
    IGBlueprint.sobolevSq (1/8) χ
      ≤ c * (∑ i ∈ Finset.range 4, ContDiffMapSupportedIn.seminorm ℝ ℂ ℝ ⊤ K i χ) ^ 2 := by
  simp only [ContDiffMapSupportedIn.seminorm_apply]
  set k : ℝ≥0∞ := ENNReal.ofReal ((2 * π) ^ 2 * (4 * π ^ 2) ^ (1/8 : ℝ)) with hk
  have hfin : k * (27 * volume (K : Set ℂ)) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (by simp) K.isCompact.measure_lt_top)
  refine ⟨(k * (27 * volume (K : Set ℂ))).toReal, ENNReal.toReal_nonneg, fun χ => ?_⟩
  set M : ℝ := ∑ i ∈ Finset.range 4, ‖ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i χ‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  have hcd : ContDiff ℝ ∞ χ := χ.contDiff
  have hcs : HasCompactSupport χ := χ.compact_supp
  have hD : ∀ x, ENNReal.ofReal (N59_2Fin.D3 χ x ^ 2)
      ≤ (K : Set ℂ).indicator (fun _ => ENNReal.ofReal (M ^ 2)) x := by
    intro x
    by_cases hx : x ∈ (K : Set ℂ)
    · rw [indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (N59_2Fin.D3_nonneg _ _) ?_ 2)
      refine Finset.sum_le_sum fun i _ => ?_
      have := (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i χ).norm_coe_le_norm x
      rwa [ContDiffMapSupportedIn.structureMapCLM_top_apply] at this
    · have h0 : N59_2Fin.D3 χ x = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have : x ∉ tsupport (iteratedFDeriv ℝ i χ) := fun h =>
          hx (χ.tsupport_subset (tsupport_iteratedFDeriv_subset i h))
        rw [image_eq_zero_of_notMem_tsupport this, norm_zero]
      rw [h0]; simp
  have h3 : InteractingSLE.Sobolev.sobolevSq (1/8) χ ≤ InteractingSLE.Sobolev.sobolevSq 3 χ := by
    unfold InteractingSLE.Sobolev.sobolevSq InteractingSLE.Sobolev.sobWeight
    refine lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖]) (by norm_num)
  have h4 : InteractingSLE.Sobolev.sobolevSq 3 χ
      ≤ 27 * (ENNReal.ofReal (M ^ 2) * volume (K : Set ℂ)) := by
    refine (N59_2Fin.sobolevSq_le hcd hcs).trans (mul_le_mul_right ?_ _)
    refine (lintegral_mono hD).trans (le_of_eq ?_)
    rw [lintegral_indicator_const K.isCompact.measurableSet]
  have h5 : ENNReal.ofReal (IGBlueprint.sobolevSq (1/8) χ)
      ≤ k * (27 * volume (K : Set ℂ)) * ENNReal.ofReal (M ^ 2) := by
    refine (N4_7.sobIG_le hcd hcs (s := 1/8) (by norm_num)).trans ?_
    refine (mul_le_mul_right (h3.trans h4) _).trans (le_of_eq ?_)
    rw [← hk]; ring
  have h6 := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin.ne ENNReal.ofReal_ne_top) h5
  have h0 : 0 ≤ IGBlueprint.sobolevSq (1/8) χ :=
    integral_nonneg fun ξ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  rwa [ENNReal.toReal_ofReal h0, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg M)] at h6

/-- The punctured plane. -/
def U0 : Window := win {z : ℂ | z ≠ 0}

lemma points_U0 : points U0 = {z : ℂ | z ≠ 0} := by
  show interior {z : ℂ | z ≠ 0} = _
  exact isOpen_ne.interior_eq

def dt (n k : ℕ) : TestC :=
  TestFunction.ofSupportedIn (Ω := ⊤) (fun _ _ => trivial) (denseSeqK U0 n k)

def good : Set DistC :=
  {T | ∀ n : ℕ, ∃ C : ℕ, ∀ k : ℕ, (T (dt n k)) ^ 2 ≤ C * IGBlueprint.sobolevSq (1/8) (dt n k)}

lemma measurableSet_good : MeasurableSet good := by
  unfold good
  simp only [ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun C => MeasurableSet.iInter fun k => ?_
  exact measurableSet_le ((measurable_distOn_apply _).pow_const 2) measurable_const

lemma good_bound {T : DistC} (hT : T ∈ good) (K : Set ℂ) (hKU : K ⊆ points U0) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ : TestC, tsupport ψ ⊆ K →
      (T ψ) ^ 2 ≤ C * IGBlueprint.sobolevSq (1/8) ψ := by
  obtain ⟨n, hn⟩ := exists_exhaustK_superset U0 hK hKU
  obtain ⟨C, hC⟩ := hT n
  refine ⟨2 * C + 1, by positivity, fun ψ hψ => ?_⟩
  set f : 𝓓^{⊤}_{exhaustK U0 n}(ℂ, ℝ) := ContDiffMapSupportedIn.of_support_subset ψ.contDiff
    ((subset_tsupport _).trans (hψ.trans hn)) with hf
  have hsub : ((exhaustK U0 n : Compacts ℂ) : Set ℂ) ⊆ ((⊤ : Opens ℂ) : Set ℂ) :=
    fun _ _ => trivial
  set ι : 𝓓^{⊤}_{exhaustK U0 n}(ℂ, ℝ) → TestC := fun g => TestFunction.ofSupportedIn hsub g
  have hfψ : ι f = ψ := TestFunction.ext fun _ => rfl
  have hcont : Continuous fun g => T (ι g) :=
    T.continuous.comp (TestFunction.continuous_ofSupportedIn hsub)
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 ((denseRange_denseSeqK U0 n) f)
  choose k hk using hu
  obtain ⟨c, hc0, hc⟩ := sob_le_norms (exhaustK U0 n)
  set N := ContDiffMapSupportedIn.seminorm ℝ ℂ ℝ ⊤ (exhaustK U0 n) with hN
  have hnorm : Tendsto (fun j => ∑ i ∈ Finset.range 4, N i (u j - f)) atTop (𝓝 0) := by
    have : ∀ i ∈ Finset.range 4, Tendsto (fun j => N i (u j - f)) atTop (𝓝 0) := by
      intro i _
      have h1 : Tendsto (fun j => u j - f) atTop (𝓝 0) := by
        simpa using hlim.sub_const f
      have hc : Continuous (N i) := (ContDiffMapSupportedIn.withSeminorms ℝ ℂ ℝ ⊤
        (exhaustK U0 n)).continuous_seminorm i
      have h2 := (hc.tendsto 0).comp h1
      rw [map_zero] at h2
      exact h2
    simpa using tendsto_finsetSum (Finset.range 4) this
  have hR : Tendsto (fun j => (C : ℝ) * (2 * IGBlueprint.sobolevSq (1/8) ψ
      + 2 * (c * (∑ i ∈ Finset.range 4, N i (u j - f)) ^ 2))) atTop
      (𝓝 ((C : ℝ) * (2 * IGBlueprint.sobolevSq (1/8) ψ + 2 * (c * 0 ^ 2)))) :=
    ((((hnorm.pow 2).const_mul c).const_mul 2).const_add _).const_mul _
  have hL : Tendsto (fun j => (T (ι (u j))) ^ 2) atTop (𝓝 ((T ψ) ^ 2)) := by
    rw [← hfψ]
    exact ((hcont.tendsto f).comp hlim).pow 2
  have hle : ∀ j, (T (ι (u j))) ^ 2 ≤ (C : ℝ) * (2 * IGBlueprint.sobolevSq (1/8) ψ
      + 2 * (c * (∑ i ∈ Finset.range 4, N i (u j - f)) ^ 2)) := by
    intro j
    have h1 : ι (u j) = dt n (k j) := by
      rw [← hk j]; rfl
    have h2 := hC (k j)
    rw [← h1] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have e : (ι (u j) : ℂ → ℝ) = fun x => ψ x + (u j - f) x := by
      funext x
      show (u j) x = ψ x + ((u j) x - ψ x)
      ring
    have h3 := sob_add_le ψ.contDiff ψ.hasCompactSupport (u j - f).contDiff (u j - f).compact_supp
      (s := 1/8) (by norm_num)
    rw [← e] at h3
    exact h3.trans (by gcongr; exact hc _)
  have h := le_of_tendsto_of_tendsto' hL hR hle
  have h0 : 0 ≤ IGBlueprint.sobolevSq (1/8) ψ :=
    integral_nonneg fun ξ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  have e : (C : ℝ) * (2 * IGBlueprint.sobolevSq (1/8) ψ + 2 * (c * 0 ^ 2))
      = 2 * C * IGBlueprint.sobolevSq (1/8) ψ := by ring
  rw [e] at h
  nlinarith

lemma mem_good {Q : ℝ} {H : DistC} {a : C(ℝ, ℝ)} (hH : NegSobolev (U := ⊤) (1/8) H)
    (ha : LocallyIntegrable (fa Q a) volume) : lat H + fd Q a ∈ good := by
  classical
  intro n
  set K : Set ℂ := (exhaustK U0 n : Set ℂ) with hKd
  have hK : IsCompact K := (exhaustK U0 n).isCompact
  have hKU : K ⊆ points U0 := exhaustK_subset U0 n
  have h0 : ∀ y ∈ K, y ≠ 0 := fun y hy => by
    have := hKU hy
    rwa [points_U0] at this
  have htop : ∀ L : Set ℂ, L ⊆ points (⊤ : Window) := fun _ _ _ => trivial
  obtain ⟨C1, hC1, b1⟩ := hH K (htop _) hK
  obtain ⟨C2, hC2, b2⟩ := hH (sat K) (htop _) (isCompact_sat hK)
  set u : ℂ → ℝ := K.indicator (fa Q a) with hu
  have hum : Measurable u := (measurable_fa Q a).indicator hK.measurableSet
  have hcont : ContinuousOn (fa Q a) K := by
    have hl : ContinuousOn (fun y : ℂ => Real.log ‖y‖) K :=
      continuous_norm.continuousOn.log fun y hy => norm_ne_zero_iff.2 (h0 y hy)
    exact (continuousOn_const.mul hl).add (a.continuous.comp_continuousOn hl.neg)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  have huM : ∀ y, |u y| ≤ |M| := by
    intro y
    by_cases hy : y ∈ K
    · rw [hu, indicator_of_mem hy, ← Real.norm_eq_abs]
      exact (hM y hy).trans (le_abs_self _)
    · rw [hu, indicator_of_notMem hy, abs_zero]; exact abs_nonneg _
  obtain ⟨C3, hC3, b3⟩ := N9_5Fin.neg_bdd (U := ⊤) hum huM (s := 1/8) (by norm_num) K (htop _) hK
  have hloc : LocallyIntegrable u volume := by
    refine (locallyIntegrable_const (|M| : ℝ)).mono hum.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]; exact huM y
  refine ⟨⌈3 * (C1 + C2 + C3)⌉₊, fun k => ?_⟩
  set ψ : TestC := dt n k with hψ
  have hψK : tsupport ψ ⊆ K := (denseSeqK U0 n k).tsupport_subset
  have hS : 0 ≤ IGBlueprint.sobolevSq (1/8) ψ :=
    integral_nonneg fun ξ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  have h1 := b1 ψ hψK
  have h2 : (H (testRad ψ)) ^ 2 ≤ C2 * IGBlueprint.sobolevSq (1/8) ψ := by
    refine (b2 (testRad ψ) (tsupport_rad hK hψK)).trans (mul_le_mul_of_nonneg_left ?_ hC2.le)
    exact sob_rad_le ψ.contDiff ψ.hasCompactSupport (by norm_num)
  have h3 : (fd Q a ψ) ^ 2 ≤ C3 * IGBlueprint.sobolevSq (1/8) ψ := by
    have e : fd Q a ψ = regular ⊤ u ψ := by
      rw [fd_apply ha, N25_2.regular_apply (by exact hloc.locallyIntegrableOn _)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ K
      · dsimp only; rw [hu, indicator_of_mem hy]; ring
      · dsimp only
        rw [image_eq_zero_of_notMem_tsupport fun h => hy (hψK h), zero_mul, mul_zero]
    rw [e]; exact b3 ψ hψK
  have e : (lat H + fd Q a) ψ = H ψ - H (testRad ψ) + fd Q a ψ := rfl
  rw [e]
  have h4 : (H ψ - H (testRad ψ) + fd Q a ψ) ^ 2
      ≤ 3 * ((H ψ) ^ 2 + (H (testRad ψ)) ^ 2 + (fd Q a ψ) ^ 2) := by
    nlinarith [sq_nonneg (H ψ + H (testRad ψ)), sq_nonneg (H ψ - fd Q a ψ),
      sq_nonneg (H (testRad ψ) + fd Q a ψ)]
  have h5 := Nat.le_ceil (3 * (C1 + C2 + C3))
  nlinarith [mul_le_mul_of_nonneg_right h5 hS]

lemma negSob_restrict {T : DistC} (hT : T ∈ good) :
    NegSobolev (1/8) (restrictField U0 T) := by
  intro K hKU hK
  obtain ⟨C, hC, b⟩ := good_bound hT K hKU hK
  refine ⟨C, hC, fun φ hφ => ?_⟩
  have htop : U0 ≤ (⊤ : Window) := le_top
  have e : (asTest ⊤ φ : ℂ → ℝ) = φ := funext fun z => N4_7.asTest_apply htop φ z
  rw [N4_7.restrictField_apply htop]
  have h := b (asTest ⊤ φ) (by rw [e]; exact hφ)
  rwa [e] at h

/-! ### The cone -/

theorem cone_exists (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2)) :
    ∃ P0 : Measure (C(ℝ, ℝ) × PlaneField), thinCone γ W P0 := by
  classical
  have hm : 0 < W / (2 * γ) := div_pos hW.1 (by linarith [hγ.1])
  set m := W / (2 * γ) with hmd
  set Q := quantumQ γ with hQ
  obtain ⟨X, hX⟩ := exists_positiveDrift m hm
  have hXp : IsProbabilityMeasure X := hX.1
  obtain ⟨Ω, _, Ph, _, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  have hhm : Measurable h := hh.1.measurable
  set α : Measure (C(ℝ, ℝ)) := (wm.prod X).map (axis m) with hα
  have hαp : IsProbabilityMeasure α := (Measure.isProbabilityMeasure_map_iff (measurable_axis m).aemeasurable).2 inferInstance
  set μ := (wm.prod X).prod Ph with hμ
  set Φ : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × Ω → C(ℝ, ℝ) × DistC :=
    fun p => (axis m p.1, lat (h p.2) + fd Q (axis m p.1)) with hΦ
  have hΦm : Measurable Φ := by
    refine ((measurable_axis m).comp measurable_fst).prodMk (measurable_distOn_iff.2 fun φ => ?_)
    have h1 : Measurable fun p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × Ω => lat (h p.2) φ :=
      (measurable_distOn_apply φ).comp (measurable_lat.comp (hhm.comp measurable_snd))
    have h2 : Measurable fun p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × Ω => fd Q (axis m p.1) φ :=
      (measurable_distOn_apply φ).comp
        ((measurable_fd Q).comp ((measurable_axis m).comp measurable_fst))
    exact h1.add h2
  have hloc : ∀ᵐ p ∂(wm.prod X), LocallyIntegrable (fa Q (axis m p)) volume := by
    have hs : MeasurableSet {p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) |
        LocallyIntegrable (fa Q (axis m p)) volume} :=
      (measurableSet_locInt Q).preimage (measurable_axis m)
    rw [Measure.ae_prod_iff_ae_ae hs]
    have hs' : MeasurableSet {p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) |
        LocallyIntegrable (fa Q (axis m (p.2, p.1))) volume} := hs.preimage measurable_swap
    have : ∀ᵐ x ∂X, ∀ᵐ b ∂wm, LocallyIntegrable (fa Q (axis m (b, x))) volume :=
      Eventually.of_forall fun x => ae_locInt Q m x
    exact (Measure.ae_ae_comm (p := fun x b => LocallyIntegrable (fa Q (axis m (b, x))) volume)
      hs').1 this
  have hlocμ : ∀ᵐ p ∂μ, LocallyIntegrable (fa Q (axis m p.1)) volume :=
    Measure.quasiMeasurePreserving_fst.ae hloc
  have hneg : ∀ᵐ o ∂Ph, NegSobolev (U := ⊤) (1/8) (h o) := by
    obtain ⟨ζ, hζ⟩ := N4_7Reg.exists_cutoffs ⊤
    have : ∀ᵐ o ∂Ph, ∀ n, InteractingSLE.Sobolev.negSobolevSq (1/8) (U := ⊤) (h o) (ζ n) < ⊤ :=
      ae_all_iff.2 fun n => N34_2.ae_negSobolevSq_wholePlane_lt_top hh (by norm_num) (ζ n)
    filter_upwards [this] with o ho
    exact N4_7Reg.negSob_of_cutoffs (by norm_num) hζ ho
  have hgood : ∀ᵐ p ∂μ, (Φ p).2 ∈ good := by
    filter_upwards [hlocμ, Measure.quasiMeasurePreserving_snd.ae hneg] with p h1 h2
    exact mem_good h2 h1
  -- the field on the cylinder
  obtain ⟨P, hPint, hPpull⟩ := exists_pull
  set g : C(ℝ, ℝ) → ℂ → ℝ := fun a z => -Q * z.re - a z.re with hg
  have hgc : ∀ a, ContinuousOn (g a) (points cylinderWindow) := fun a =>
    ((continuous_const.mul Complex.continuous_re).sub
      (a.continuous.comp Complex.continuous_re)).continuousOn
  set pl : C(ℝ, ℝ) × DistC → Fld cylinderWindow :=
    fun a => pullAdd cylinderWindow cylinderChart (g a.1) a.2 with hpl
  have hplm : Measurable pl := by
    have := N21_2Fin.measurable_pullAdd_chartFamily (Ω := C(ℝ, ℝ)) (U := ⊤) (V := cylinderWindow)
      (fun _ => cylinderChart) g (fun _ => diff_chart.differentiableOn) (fun _ => inj_chart)
      (fun _ _ _ => trivial) (fun _ _ => measurable_const) hgc
      (fun z _ => (ContinuousMap.measurable_eval z.re).const_sub _)
    exact this.comp (measurable_snd.prodMk measurable_fst)
  set Λ : Ω → Fld cylinderWindow :=
    fun o => pullAdd cylinderWindow cylinderChart (fun _ => 0) (lat (h o)) with hΛ
  have hΛapp : ∀ o φ, Λ o φ = lat (h o) (P φ) := by
    intro o φ
    rw [hΛ]
    dsimp only
    rw [hPpull (fun _ => 0) continuousOn_const]
    simp
  have hΛm : Measurable Λ := by
    refine measurable_distOn_iff.2 fun φ => ?_
    simp_rw [hΛapp]
    exact (measurable_distOn_apply _).comp (measurable_lat.comp hhm)
  have hplΦ : ∀ᵐ p ∂μ, pl (Φ p) = Λ p.2 := by
    filter_upwards [hlocμ] with p hp
    refine DFunLike.ext _ _ fun φ => ?_
    rw [hΛapp]
    simp only [hpl, hΦ]
    rw [hPpull _ (hgc _)]
    have e1 : (lat (h p.2) + fd Q (axis m p.1)) (P φ)
        = lat (h p.2) (P φ) + fd Q (axis m p.1) (P φ) := rfl
    rw [e1, add_assoc, add_eq_left, fd_apply hp]
    have e2 : ∫ y, P φ y * fa Q (axis m p.1) y
        = ∫ z, fa Q (axis m p.1) (cylinderChart z) * φ z := by
      rw [← hPint]
      exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    have e3 : ∫ z, g (axis m p.1) z * φ z
        = -∫ z, fa Q (axis m p.1) (cylinderChart z) * φ z := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [fa_chart, hg]
      ring
    rw [e2, e3, add_neg_cancel]
  set G : Measure (Fld cylinderWindow) := Ph.map Λ with hG
  have hGp : IsProbabilityMeasure G := (Measure.isProbabilityMeasure_map_iff hΛm.aemeasurable).2 inferInstance
  have hfst : (μ.map Φ).map Prod.fst = α := by
    rw [Measure.map_map measurable_fst hΦm]
    have : (Prod.fst ∘ Φ) = axis m ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map (measurable_axis m) measurable_fst, hα, hμ,
      Measure.map_fst_prod]
    simp
  have hjm : Measurable fun a : C(ℝ, ℝ) × DistC => (a.1, pl a) := measurable_fst.prodMk hplm
  have hjoint : (μ.map Φ).map (fun a => (a.1, pl a)) = α.prod G := by
    rw [Measure.map_map hjm hΦm]
    have e : μ.map ((fun a => (a.1, pl a)) ∘ Φ) = μ.map (Prod.map (axis m) Λ) := by
      refine Measure.map_congr ?_
      filter_upwards [hplΦ] with p hp
      exact Prod.ext rfl hp
    rw [e, hμ, ← Measure.map_prod_map _ _ (measurable_axis m) hΛm]
  have hsnd : (μ.map Φ).map pl = G := by
    have : pl = Prod.snd ∘ fun a => (a.1, pl a) := rfl
    rw [this, ← Measure.map_map measurable_snd hjm, hjoint, Measure.map_snd_prod]
    simp
  refine ⟨μ.map Φ, wm, X, G, wm_brownian, hX, ⟨hGp, fun φ => ?_⟩, ?_, hfst, ?_, ?_⟩
  -- the law of the lateral part
  · set ψ : TestC := P φ with hψ
    set χ : TestC := ψ - testRad ψ with hχ
    have hχ0 : ∫ z, χ z = 0 := by
      have i1 : Integrable (fun z => ψ z) :=
        ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
      have i2 : Integrable (fun z => rad ψ z) :=
        (testRad ψ).continuous.integrable_of_hasCompactSupport (testRad ψ).hasCompactSupport
      calc ∫ z, χ z = ∫ z, (ψ z - rad ψ z) := rfl
        _ = (∫ z, ψ z) - ∫ z, rad ψ z := integral_sub i1 i2
        _ = 0 := by rw [integral_rad ψ.continuous ψ.hasCompactSupport, sub_self]
    set χ0 : TestC0 := ⟨χ, hχ0⟩ with hχ0d
    have hZm : Measurable fun o => h o χ := (measurable_distOn_apply χ).comp hhm
    have hgauss : HasGaussianLaw (fun o => h o χ) Ph := hh.1.gaussian.hasGaussianLaw_eval χ0
    have hmean : ∫ o, h o χ ∂Ph = 0 := hh.1.centered χ0
    have hvar : Var[fun o => h o χ; Ph] = logCov χ χ := by
      rw [← covariance_self hZm.aemeasurable]
      exact hh.1.covariance_eq χ0 χ0
    have hlaw : Ph.map (fun o => h o χ) = gaussianReal 0 (logCov χ χ).toNNReal := by
      have e := IsGaussian.eq_gaussianReal (Ph.map fun o => h o χ) hgauss.isGaussian_map
      rw [integral_map hZm.aemeasurable (by fun_prop),
        variance_map (by fun_prop) hZm.aemeasurable] at e
      simp only [id_eq, Function.id_comp, hmean, hvar] at e
      exact e
    have hv0 : 0 ≤ logCov χ χ := hvar ▸ variance_nonneg _ _
    have hcis : Measurable fun H : Fld cylinderWindow => cis (H φ) := by
      have : Continuous cis := by unfold cis; fun_prop
      exact this.measurable.comp (measurable_distOn_apply φ)
    have hL : ∫ H, cis (H φ) ∂G = charFun (Ph.map fun o => h o χ) 1 := by
      rw [hG, integral_map hΛm.aemeasurable hcis.aestronglyMeasurable,
        charFun_apply_real, integral_map hZm.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun o => ?_)
      dsimp only
      have e : Λ o φ = h o χ := by rw [hΛapp, lat_apply, hχ, map_sub]
      rw [e]
      unfold cis
      rw [Complex.ofReal_one, one_mul]
    have hker : logCov χ χ
        = ∫ z, ∫ w, lateralKernel fullTurn true z w * φ z * φ w := by
      have h1 : logCov χ χ = ∫ x, ψ x * ∫ y, (Real.log (max ‖x‖ ‖y‖) - Real.log ‖x - y‖) * ψ y :=
        logCov_lat ψ
      rw [h1]
      set F : ℂ → ℝ := fun x => ∫ y, (Real.log (max ‖x‖ ‖y‖) - Real.log ‖x - y‖) * ψ y with hF
      have h2 : ∫ x, ψ x * F x = ∫ z, F (cylinderChart z) * φ z := by
        rw [← hPint]
        exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
      rw [h2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      by_cases hz : φ z = 0
      · simp [hz]
      have hzV : z ∈ points cylinderWindow := φ.tsupport_subset (subset_tsupport _ hz)
      have h3 : F (cylinderChart z) = ∫ w,
          (Real.log (max ‖cylinderChart z‖ ‖cylinderChart w‖)
            - Real.log ‖cylinderChart z - cylinderChart w‖) * φ w :=
        hPint (fun y => Real.log (max ‖cylinderChart z‖ ‖y‖) - Real.log ‖cylinderChart z - y‖) φ
      rw [h3, ← integral_mul_const]
      have hne : ∀ᵐ w : ℂ, w ≠ z := by simp [ae_iff]
      refine integral_congr_ae ?_
      filter_upwards [hne] with w hw
      by_cases hw0 : φ w = 0
      · simp [hw0]
      have hwV : w ∈ points cylinderWindow := φ.tsupport_subset (subset_tsupport _ hw0)
      rw [kernel_chart fun e => hw (inj_chart hzV hwV e).symm]
      ring
    rw [hL, hlaw, charFun_gaussianReal]
    unfold charGaussian
    rw [Real.coe_toNNReal _ hv0, hker]
    simp
  -- the Sobolev condition
  · have hmeas : MeasurableSet {a : C(ℝ, ℝ) × DistC | a.2 ∈ good} :=
      measurableSet_good.preimage measurable_snd
    have h1 : ∀ᵐ a ∂(μ.map Φ), a.2 ∈ good := (ae_map_iff hΦm.aemeasurable hmeas).2 hgood
    filter_upwards [h1] with a ha
    exact negSob_restrict ha
  · show Coupling ((μ.map Φ).map fun a => (a.1, pl a)) ((μ.map Φ).map Prod.fst) G
    rw [hjoint, hfst]
    exact ⟨by rw [Measure.map_fst_prod]; simp, by rw [Measure.map_snd_prod]; simp⟩
  · show IndepFun (fun a => a.1) pl (μ.map Φ)
    have : IsProbabilityMeasure (μ.map Φ) := (Measure.isProbabilityMeasure_map_iff hΦm.aemeasurable).2 inferInstance
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable hplm.aemeasurable,
      hjoint]
    show α.prod G = ((μ.map Φ).map Prod.fst).prod ((μ.map Φ).map pl)
    rw [hfst, hsnd]

end IGBlueprint.Lib.N76_4Cone
