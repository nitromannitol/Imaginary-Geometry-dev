import IGBlueprint.Lib.N19_4FinGap
import InteractingSLE.Spec.Sec6.Prop65Path
import InteractingSLE.Spec.ZhanGT4.CrosscutRestart

/-!
# Node 19.4: the inverse gaps are integrable

`noise_sup`: the supremum of a Brownian motion on `[0,1]` has a finite mean. `gap_int`: along a run of the word
`(l, r)`, `0 ≤ l, r`, the integrals of the two inverse gaps up to time `1` have finite means.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_4Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE

variable {K l r : ℝ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The supremum of the noise has a finite mean.** -/
theorem noise_sup {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hB : IsFilteredBrownianReal F B P) :
    ∃ S : Ω → ℝ≥0∞, ∫⁻ ω, S ω ∂P ≠ ⊤ ∧ ∀ᵐ ω ∂P, ∀ s : ℝ≥0, s ≤ 1 → ‖B s ω‖ₑ ≤ S ω := by
  obtain ⟨B', hm, hc, h0, hB', hae⟩ := ZhanGT4.exists_continuous_version_zero hB
  have hF := Girsanov.isFilteredPreBrownian_of_isFilteredBrownianReal hB'
  have hM := ProbabilityTheory.IsPreBrownianReal.isMartingale B' (usualAugmentation F P) P
  refine ⟨fun ω => ⨆ t : Icc (0 : ℝ≥0) 1, ‖B' t ω‖ₑ, ?_, hae.mono fun ω h s hs => ?_⟩
  · have h1 := Sec6.Prop65.lintegral_iSup_rpow_le hM hc 1
    have h2 : ∫⁻ ω, ‖B' 1 ω‖ₑ ^ (4 : ℝ) ∂P ≠ ⊤ := by
      have h3 := hB'.integrable_abs_incr_pow (zero_le_one : (0 : ℝ≥0) ≤ 1) 4
      refine ne_of_eq_of_ne (lintegral_congr fun ω => ?_) h3.2.ne
      show _ = ‖|B' 1 ω - B' 0 ω| ^ 4‖ₑ
      rw [h0, sub_zero, enorm_pow, Real.enorm_abs]
      exact_mod_cast ENNReal.rpow_natCast _ 4
    have h4 := ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      ENNReal.ofReal_ne_top) h2) h1
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, h4⟩) ?_
    calc ∫⁻ ω, (⨆ t : Icc (0 : ℝ≥0) 1, ‖B' t ω‖ₑ) ∂P
        ≤ ∫⁻ ω, (1 + (⨆ t : Icc (0 : ℝ≥0) 1, ‖B' t ω‖ₑ) ^ (4 : ℝ)) ∂P := by
          refine lintegral_mono fun ω => ?_
          rcases le_total (⨆ t : Icc (0 : ℝ≥0) 1, ‖B' t ω‖ₑ) 1 with h | h
          · exact h.trans le_self_add
          · refine le_trans ?_ le_add_self
            calc _ = (⨆ t : Icc (0 : ℝ≥0) 1, ‖B' t ω‖ₑ) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
              _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le h (by norm_num)
      _ = _ := by rw [lintegral_add_left measurable_const]; simp
  · rw [← h s]
    exact le_iSup (fun t : Icc (0 : ℝ≥0) 1 => ‖B' t ω‖ₑ) ⟨s, zero_le, hs⟩

/-- A path which grows at most by `N + m ∫ 1/f` between two times. -/
theorem grow_le {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {N m : ℝ} (hm : 0 ≤ m)
    (hi : IntervalIntegrable (fun s => (f s)⁻¹) volume 0 1)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, f 1 - f s ≤ N + m * ∫ u in s..1, (f u)⁻¹) : f 1 ≤ 1 + N + m := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ {u | f u ≤ 1}) :=
    isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  obtain ⟨s, ⟨hs, hs1⟩, hmax⟩ := hK.exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, by
    show f 0 ≤ 1; rw [h0]; exact zero_le_one⟩
  have hs1 : f s ≤ 1 := hs1
  have h1 := h s hs
  have h2 : ∫ u in s..1, (f u)⁻¹ ≤ ∫ _u in s..1, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hs.2 (hi.mono_set ?_) intervalIntegrable_const fun u hu => ?_
    · rw [uIcc_of_le hs.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hs.1
    · refine inv_le_one_of_one_le₀ ?_
      by_contra hn
      have : u ≤ s := hmax ⟨⟨hs.1.trans hu.1.le, hu.2.le⟩, (not_le.1 hn).le⟩
      linarith [hu.1]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  nlinarith [hs.1, hs.2, mul_le_mul_of_nonneg_left h2 hm]

namespace Ok

variable {c : Curve} {b : ℝ≥0 → ℝ}

theorem gL_zero (h : Ok K l r c b) : gL c 0 = 0 := by
  have := h.left 0
  rw [NNReal.coe_zero, drv_zero, iL, intervalIntegral.integral_same] at this
  linarith

theorem gR_zero (h : Ok K l r c b) : gR c 0 = 0 := by
  have := h.right 0
  rw [NNReal.coe_zero, drv_zero, iR, intervalIntegral.integral_same] at this
  linarith

theorem gL_eq (h : Ok K l r c b) (t : ℝ≥0) : gL c t = √K * b t + (l + 2) * iL c t - r * iR c t := by
  have h1 := h.left t
  have h2 := h.eq t
  rw [mart, Real.toNNReal_coe] at h2
  linarith

theorem gR_eq (h : Ok K l r c b) (t : ℝ≥0) : gR c t = -(√K * b t) + (r + 2) * iR c t - l * iL c t := by
  have h1 := h.right t
  have h2 := h.eq t
  rw [mart, Real.toNNReal_coe] at h2
  linarith

theorem iL_sub (h : Ok K l r c b) (s t : ℝ≥0) : iL c t - iL c s = ∫ u in (s : ℝ)..t, (gL c u)⁻¹ :=
  intervalIntegral.integral_interval_sub_left (h.intL t) (h.intL s)

theorem iR_sub (h : Ok K l r c b) (s t : ℝ≥0) : iR c t - iR c s = ∫ u in (s : ℝ)..t, (gR c u)⁻¹ :=
  intervalIntegral.integral_interval_sub_left (h.intR t) (h.intR s)

theorem iL_mono (h : Ok K l r c b) {s t : ℝ≥0} (hst : s ≤ t) : iL c s ≤ iL c t := by
  have h1 := h.iL_sub s t
  have h2 : 0 ≤ ∫ u in (s : ℝ)..t, (gL c u)⁻¹ :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hst) fun u _ => inv_nonneg.2 (gL_nonneg c u)
  linarith

theorem iR_mono (h : Ok K l r c b) {s t : ℝ≥0} (hst : s ≤ t) : iR c s ≤ iR c t := by
  have h1 := h.iR_sub s t
  have h2 : 0 ≤ ∫ u in (s : ℝ)..t, (gR c u)⁻¹ :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hst) fun u _ => inv_nonneg.2 (gR_nonneg c u)
  linarith

/-- **The two integrals are bounded by the noise.** -/
theorem int_le (h : Ok K l r c b) (hl : 0 ≤ l) (hr : 0 ≤ r) {N : ℝ} (hN : ∀ s : ℝ≥0, s ≤ 1 → |b s| ≤ N) :
    iL c 1 + iR c 1 ≤ 1 + 2 * (√K * N) + (l + r + 4) / 2 := by
  have hq := Real.sqrt_nonneg K
  have hb : ∀ s : ℝ≥0, s ≤ 1 → |√K * b s| ≤ √K * N := fun s hs => by
    rw [abs_mul, abs_of_nonneg hq]; exact mul_le_mul_of_nonneg_left (hN s hs) hq
  have b1 := abs_le.1 (hb 1 le_rfl)
  have e1 : ((1 : ℝ≥0) : ℝ) = 1 := NNReal.coe_one
  have hL : gL c 1 ≤ 1 + 2 * (√K * N) + (l + 2) := by
    refine grow_le (gL_cont c) h.gL_zero (by linarith) (by simpa using h.intL 1) fun s hs => ?_
    lift s to ℝ≥0 using hs.1
    have hs1 : s ≤ 1 := by exact_mod_cast hs.2
    have b2 := abs_le.1 (hb s hs1)
    have h1 := h.gL_eq 1
    have h2 := h.gL_eq s
    have h3 := h.iL_sub s 1
    have h4 := mul_le_mul_of_nonneg_left (h.iR_mono hs1) hr
    rw [e1] at h1 h3 h4
    rw [← h3, h1, h2]
    nlinarith
  have hR : gR c 1 ≤ 1 + 2 * (√K * N) + (r + 2) := by
    refine grow_le (gR_cont c) h.gR_zero (by linarith) (by simpa using h.intR 1) fun s hs => ?_
    lift s to ℝ≥0 using hs.1
    have hs1 : s ≤ 1 := by exact_mod_cast hs.2
    have b2 := abs_le.1 (hb s hs1)
    have h1 := h.gR_eq 1
    have h2 := h.gR_eq s
    have h3 := h.iR_sub s 1
    have h4 := mul_le_mul_of_nonneg_left (h.iL_mono hs1) hl
    rw [e1] at h1 h3 h4
    rw [← h3, h1, h2]
    nlinarith
  have h1 := h.left 1
  have h2 := h.right 1
  rw [e1] at h1 h2
  linarith

end Ok

/-- **The two integrals have finite means.** -/
theorem gap_int {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hB : IsFilteredBrownianReal F B P) {U : Ω → Curve} (hU : AEMeasurable U P)
    (h : ∀ᵐ ω ∂P, Ok K l r (U ω) fun t => B t ω) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    Integrable (fun ω => iL (U ω) 1) P ∧ Integrable (fun ω => iR (U ω) 1) P := by
  obtain ⟨S, hS, hS'⟩ := noise_sup hB
  have hq := Real.sqrt_nonneg K
  have key : ∀ᵐ ω ∂P, ENNReal.ofReal (iL (U ω) 1 + iR (U ω) 1) ≤
      ENNReal.ofReal (1 + (l + r + 4) / 2) + ENNReal.ofReal (2 * √K) * S ω := by
    filter_upwards [h, hS'] with ω h1 h2
    by_cases hT : S ω = ⊤
    · by_cases hK : √K = 0
      · obtain ⟨N, hN⟩ : ∃ N : ℝ, iL (U ω) 1 + iR (U ω) 1 ≤ 1 + 2 * (√K * N) + (l + r + 4) / 2 := by
          refine ⟨0, ?_⟩
          have h4 : Ok K l r (U ω) fun _ => 0 :=
            ⟨h1.intL, h1.intR, fun t => by rw [h1.eq t, hK]; ring, h1.left, h1.right, h1.nzL, h1.nzR⟩
          exact h4.int_le hl hr fun s _ => by simp
        rw [hK] at hN ⊢
        refine (ENNReal.ofReal_le_ofReal (q := 1 + (l + r + 4) / 2) (by linarith)).trans le_self_add
      · rw [hT, ENNReal.mul_top (by
          rw [Ne, ENNReal.ofReal_eq_zero, not_le]
          have := lt_of_le_of_ne hq (Ne.symm hK); positivity), add_top]
        exact le_top
    · have h3 : ∀ s : ℝ≥0, s ≤ 1 → |B s ω| ≤ (S ω).toReal := fun s hs => by
        have := ENNReal.toReal_mono hT (h2 s hs)
        rwa [toReal_enorm, Real.norm_eq_abs] at this
      have h4 := h1.int_le hl hr h3
      have h5 : (0 : ℝ) ≤ (S ω).toReal := ENNReal.toReal_nonneg
      rw [← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by linarith)
        (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hfin : ∫⁻ ω, ENNReal.ofReal (iL (U ω) 1 + iR (U ω) 1) ∂P < ⊤ := by
    refine (lintegral_mono_ae key).trans_lt ?_
    rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS.lt_top⟩
  have hmL := (iL_meas 1).comp_aemeasurable hU
  have hmR := (iR_meas 1).comp_aemeasurable hU
  have pL : ∀ c, 0 ≤ iL c 1 := fun c =>
    intervalIntegral.integral_nonneg zero_le_one fun u _ => inv_nonneg.2 (gL_nonneg c u)
  have pR : ∀ c, 0 ≤ iR c 1 := fun c =>
    intervalIntegral.integral_nonneg zero_le_one fun u _ => inv_nonneg.2 (gR_nonneg c u)
  have hsum : Integrable (fun ω => iL (U ω) 1 + iR (U ω) 1) P := by
    refine ⟨(hmL.add hmR).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => add_nonneg (pL _) (pR _))]
    exact hfin
  exact ⟨hsum.mono' hmL.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pL _)]; linarith [pR (U ω)]),
    hsum.mono' hmR.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pR _)]; linarith [pL (U ω)])⟩

end IGBlueprint.Lib.N19_4Fin
