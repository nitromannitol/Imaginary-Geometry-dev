import InteractingSLE.Foundations.Brownian.Harmonic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import QuantumZipper.Common.Basic

/-!
# Two facts on the exit of planar Brownian motion

Both come from the exit of an annulus through its inner circle: points are not hit, and the upper half plane is left.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InnerProductSpace InteractingSLE
open scoped NNReal ENNReal

namespace MoT.Pf.S02_Hit

/-- The open ann `{r < |w − p| < R}`. -/
def ann (p : ℂ) (r R : ℝ) : Set ℂ := {w | r < ‖w - p‖ ∧ ‖w - p‖ < R}

lemma mem_ann {p w : ℂ} {r R : ℝ} : w ∈ ann p r R ↔ r < ‖w - p‖ ∧ ‖w - p‖ < R := Iff.rfl

lemma isOpen_ann (p : ℂ) (r R : ℝ) : IsOpen (ann p r R) :=
  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

lemma isBounded_ann (p : ℂ) (r R : ℝ) : Bornology.IsBounded (ann p r R) := by
  refine (Metric.isBounded_ball (x := p) (r := R)).subset fun w hw => ?_
  rw [Metric.mem_ball, dist_eq_norm]
  exact hw.2

lemma closure_ann_subset (p : ℂ) (r R : ℝ) :
    closure (ann p r R) ⊆ {w | r ≤ ‖w - p‖ ∧ ‖w - p‖ ≤ R} :=
  closure_minimal (fun _ hw => ⟨hw.1.le, hw.2.le⟩)
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))

lemma harmonicOnNhd_log_ann (p : ℂ) {r R : ℝ} (hr : 0 < r) :
    HarmonicOnNhd (fun w : ℂ => Real.log ‖w - p‖) (closure (ann p r R)) := by
  intro w hw
  have hw' : r ≤ ‖w - p‖ ∧ ‖w - p‖ ≤ R := closure_ann_subset p r R hw
  have hne : w - p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw'
    exact absurd hw'.1 (not_le.2 hr)
  exact (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm hne

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {Z : ℝ≥0 → Ω → ℂ}

/-- **The logarithmic annulus calculation.** For `0 < r < |z − p| < R`, planar Brownian motion
started at `z` leaves the ann `{r < |w − p| < R}` through the inner circle with probability
`log(R/|z − p|) / log(R/r)`. -/
theorem measureReal_exit_inner (hZ : IsPlanarBrownian 𝓕 Z P) {z : ℂ}
    (hz : ∀ ω, Z 0 ω = z) {p : ℂ} {r R : ℝ} (hr : 0 < r) (hrz : r < ‖z - p‖)
    (hzR : ‖z - p‖ < R) :
    P.real {ω | ‖exitPoint (ann p r R) (Z · ω) - p‖ ≤ r}
      = Real.log (R / ‖z - p‖) / Real.log (R / r) := by
  have hP := hZ.isProbabilityMeasure
  set A := ann p r R with hA
  have hAo := isOpen_ann p r R
  have hzA : z ∈ A := ⟨hrz, hzR⟩
  have hrR : r < R := hrz.trans hzR
  have hfin := hZ.ae_exitTime_lt_top hz hAo (isBounded_ann p r R)
  have hmean := hZ.integral_exitPoint_eq hz hAo (isBounded_ann p r R) hzA
    (harmonicOnNhd_log_ann p hr)
  set X : Ω → ℂ := fun ω => exitPoint A (Z · ω) with hX
  have hXm : Measurable X := measurable_exitPoint hZ.measurable' hZ.continuous hAo
  set S : Set Ω := {ω | ‖X ω - p‖ ≤ r} with hS
  have hSm : MeasurableSet S :=
    measurableSet_le ((hXm.sub measurable_const).norm) measurable_const
  -- on the exit event, the exit point is on one of the two circles
  have h0 : ∀ ω, (fun t => Z t ω) 0 ∈ A := fun ω => by simpa [hz ω] using hzA
  have hcirc : ∀ᵐ ω ∂P, Real.log ‖X ω - p‖ =
      S.indicator (fun _ => Real.log r) ω + Sᶜ.indicator (fun _ => Real.log R) ω := by
    filter_upwards [hfin] with ω hω
    have hcl := closure_ann_subset p r R
      (exitPoint_mem_closure hAo (hZ.continuous ω) (h0 ω) hω.ne)
    have hnA := exitPoint_not_mem hAo (hZ.continuous ω) hω.ne
    rw [mem_ann, not_and_or, not_lt, not_lt] at hnA
    by_cases hωS : ω ∈ S
    · have heq : ‖X ω - p‖ = r := le_antisymm hωS hcl.1
      rw [indicator_of_mem hωS, indicator_of_notMem (show ω ∉ Sᶜ from fun h => h hωS), add_zero,
        heq]
    · have hgt : r < ‖X ω - p‖ := lt_of_not_ge hωS
      have heq : ‖X ω - p‖ = R := by
        rcases hnA with h | h
        · exact absurd h (not_le.2 hgt)
        · exact le_antisymm hcl.2 h
      rw [indicator_of_notMem hωS, indicator_of_mem (show ω ∈ Sᶜ from hωS), zero_add, heq]
  have hint : ∫ ω, Real.log ‖X ω - p‖ ∂P = P.real S * Real.log r + (1 - P.real S) * Real.log R := by
    rw [integral_congr_ae hcirc, integral_add ((integrable_const _).indicator hSm)
      ((integrable_const _).indicator hSm.compl), integral_indicator_const _ hSm,
      integral_indicator_const _ hSm.compl, probReal_compl_eq_one_sub hSm, smul_eq_mul,
      smul_eq_mul]
  have hmean' : ∫ ω, Real.log ‖X ω - p‖ ∂P = Real.log ‖z - p‖ := hmean
  rw [hmean'] at hint
  have hzp : 0 < ‖z - p‖ := hr.trans hrz
  have hR0 : 0 < R := hr.trans hrR
  have hlog : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).2 hrR)
  rw [Real.log_div hR0.ne' hzp.ne', Real.log_div hR0.ne' hr.ne']
  rw [Real.log_div hR0.ne' hr.ne'] at hlog
  rw [eq_div_iff hlog.ne']
  linarith

/-- **Points are polar for planar Brownian motion.** Started at `z ≠ p`, planar Brownian motion
almost surely never visits `p`. -/
theorem ae_ne_of_ne (hZ : IsPlanarBrownian 𝓕 Z P) {z : ℂ} (hz : ∀ ω, Z 0 ω = z) {p : ℂ}
    (hp : z ≠ p) : ∀ᵐ ω ∂P, ∀ t, Z t ω ≠ p := by
  have hP := hZ.isProbabilityMeasure
  set d := ‖z - p‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hp)
  -- `E R`: the path visits `p` before leaving the ball `B(p, R)`
  set E : ℕ → Set Ω := fun R => {ω | ∃ t, Z t ω = p ∧ ∀ s ≤ t, ‖Z s ω - p‖ < R} with hE
  have hcover : {ω | ¬ ∀ t, Z t ω ≠ p} ⊆ ⋃ R, E R := by
    intro ω hω
    simp only [mem_ofPred_eq, not_forall, not_not] at hω
    obtain ⟨t, ht⟩ := hω
    have hcpt : IsCompact ((fun s => ‖Z s ω - p‖) '' Icc 0 t) :=
      isCompact_Icc.image (((hZ.continuous ω).sub continuous_const).norm)
    obtain ⟨M, hM⟩ := hcpt.isBounded.bddAbove
    obtain ⟨R, hR⟩ := exists_nat_gt M
    refine mem_iUnion.2 ⟨R, t, ht, fun s hs => ?_⟩
    exact (hM ⟨s, ⟨bot_le, hs⟩, rfl⟩).trans_lt hR
  have hnull : ∀ R : ℕ, P (E R) = 0 := by
    intro R
    by_cases hRd : (R : ℝ) ≤ d
    · -- the path starts outside `B(p, R)`
      have : E R = ∅ := by
        ext ω
        simp only [hE, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro t _ hball
        have := hball 0 bot_le
        rw [hz ω] at this
        exact absurd this (not_lt.2 hRd)
      rw [this, measure_empty]
    push Not at hRd
    set a := Real.log (R / d) with ha
    have ha0 : 0 < a := Real.log_pos ((one_lt_div hd0).2 hRd)
    -- for every `k ≥ 1`, `P(E R) ≤ a / k`, using the ann with inner radius `d e^{-k}`
    have hbd : ∀ k : ℕ, 1 ≤ k → P.real (E R) ≤ a / k := by
      intro k hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      set r := d * Real.exp (-(k : ℝ)) with hrdef
      have hr0 : 0 < r := mul_pos hd0 (Real.exp_pos _)
      have hrd : r < d := by
        rw [hrdef]
        calc d * Real.exp (-(k : ℝ)) < d * 1 :=
              mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.2 (by linarith)) hd0
          _ = d := mul_one d
      have hsub : E R ⊆ {ω | ‖exitPoint (ann p r R) (Z · ω) - p‖ ≤ r} := by
        rintro ω ⟨t, ht, hball⟩
        have hτle : exitTime (ann p r R) (Z · ω) ≤ t := by
          refine exitTime_le_of_not_mem (γ := (Z · ω)) ?_
          simp only [ht, mem_ann, sub_self, norm_zero, not_and, not_lt]
          intro h; exact absurd h (not_lt.2 hr0.le)
        have hne : exitTime (ann p r R) (Z · ω) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.coe_ne_top hτle
        have hnA := exitPoint_not_mem (isOpen_ann p r R) (hZ.continuous ω) hne
        have hle : (exitTime (ann p r R) (Z · ω)).toNNReal ≤ t :=
          (ENNReal.toNNReal_le_toNNReal hne ENNReal.coe_ne_top).2 hτle
        have hlt : ‖exitPoint (ann p r R) (Z · ω) - p‖ < R := hball _ hle
        rw [mem_ann, not_and_or, not_lt, not_lt] at hnA
        rcases hnA with h | h
        · exact h
        · exact absurd h (not_le.2 hlt)
      have hform := measureReal_exit_inner hZ hz hr0 hrd hRd
      have hlogr : Real.log ((R : ℝ) / r) = a + k := by
        have hR0 : (R : ℝ) ≠ 0 := (hd0.trans hRd).ne'
        rw [hrdef, ha, Real.log_div hR0 hr0.ne', Real.log_mul hd0.ne'
          (Real.exp_pos _).ne', Real.log_exp, Real.log_div hR0 hd0.ne']
        ring
      calc P.real (E R) ≤ P.real {ω | ‖exitPoint (ann p r R) (Z · ω) - p‖ ≤ r} :=
            measureReal_mono hsub
        _ = a / (a + k) := by rw [hform, hlogr]
        _ ≤ a / k := div_le_div_of_nonneg_left ha0.le hk0 (by linarith)
    have hle0 : P.real (E R) ≤ 0 :=
      ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat a) (eventually_atTop.2 ⟨1, hbd⟩)
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm hle0 measureReal_nonneg)
  refine ae_iff.2 (measure_mono_null hcover (measure_iUnion_null hnull))

/-- From a point of the upper half plane, planar Brownian motion leaves it almost surely. -/
theorem ae_exitTime_H_lt_top (hZ : IsPlanarBrownian 𝓕 Z P) {z : ℂ} (hz : ∀ ω, Z 0 ω = z)
    (hzH : z ∈ QuantumZipper.H) : ∀ᵐ ω ∂P, exitTime QuantumZipper.H (Z · ω) < ⊤ := by
  have hP := hZ.isProbabilityMeasure
  have hy : 0 < z.im := hzH
  set p : ℂ := -Complex.I with hp
  set d := ‖z - p‖ with hd
  have hd1 : 1 < d := by
    have h := Complex.abs_im_le_norm (z - p)
    have him : (z - p).im = z.im + 1 := by simp [hp]
    rw [him, abs_of_pos (by linarith)] at h
    linarith
  have hd0 : 0 < d := zero_lt_one.trans hd1
  set S : Set Ω := {ω | exitTime QuantumZipper.H (Z · ω) < ⊤} with hS
  have hSm : MeasurableSet S :=
    measurableSet_lt (measurable_exitTime hZ.measurable' hZ.continuous QuantumZipper.isOpen_H) measurable_const
  -- the path leaves `ℍ` if it leaves the annulus around `-i` through the inner circle of radius one
  have hbd : ∀ k : ℕ, d < k → Real.log ((k : ℝ) / d) / Real.log k ≤ P.real S := by
    intro k hk
    have hform := measureReal_exit_inner hZ hz (p := p) one_pos hd1 hk
    rw [div_one] at hform
    rw [← hform]
    have hfin := hZ.ae_exitTime_lt_top hz (isOpen_ann p 1 k) (isBounded_ann p 1 k)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hfin] with ω hω hin
    have hin' : ‖exitPoint (ann p 1 k) (Z · ω) - p‖ ≤ 1 := hin
    have hnH : exitPoint (ann p 1 k) (Z · ω) ∉ QuantumZipper.H := by
      intro h
      have h0 : 0 < (exitPoint (ann p 1 k) (Z · ω)).im := h
      have h1 := Complex.abs_im_le_norm (exitPoint (ann p 1 k) (Z · ω) - p)
      have him : (exitPoint (ann p 1 k) (Z · ω) - p).im = (exitPoint (ann p 1 k) (Z · ω)).im + 1 := by simp [hp]
      rw [him, abs_of_pos (by linarith)] at h1
      linarith
    have h2 : exitTime QuantumZipper.H (Z · ω) ≤ (exitTime (ann p 1 k) (Z · ω)).toNNReal :=
      exitTime_le_of_not_mem (γ := (Z · ω)) hnH
    exact h2.trans_lt ENNReal.coe_lt_top
  have hlim : Tendsto (fun k : ℕ => Real.log ((k : ℝ) / d) / Real.log k) atTop (𝓝 1) := by
    have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h : Tendsto (fun k : ℕ => 1 - Real.log d / Real.log k) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0, eventually_gt_atTop 0] with k hk hk0
    have hk0' : (k : ℝ) ≠ 0 := by positivity
    rw [Real.log_div hk0' hd0.ne', sub_div, div_self hk.ne']
  have h1 : 1 ≤ P.real S := by
    refine le_of_tendsto hlim ?_
    obtain ⟨K, hK⟩ := exists_nat_gt d
    refine eventually_atTop.2 ⟨K, fun k hk => hbd k (hK.trans_le (by exact_mod_cast hk))⟩
  have h2 : P S = 1 := by
    refine le_antisymm prob_le_one ?_
    have := ENNReal.ofReal_le_of_le_toReal h1
    rwa [ENNReal.ofReal_one] at this
  exact (mem_ae_iff_prob_eq_one hSm).2 h2

end MoT.Pf.S02_Hit
