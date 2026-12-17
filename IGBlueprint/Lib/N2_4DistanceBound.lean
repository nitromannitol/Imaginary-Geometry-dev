import IGBlueprint.Lib.N2_4RatioBound

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_4

open InteractingSLE InteractingSLE.Aux25

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {q ρ sk x y a R d K M : ℝ}
  {τ : Ω → ℝ≥0} {u v : Ω → ℝ → ℝ}

/-- The path stays below the ratio barrier and inside the ball until contact. -/
def WithinLandingBounds (sk a R : ℝ) (B : ℝ≥0 → ℝ) (u v : ℝ → ℝ) (τ : ℝ≥0) : Prop :=
  ∀ t : ℝ≥0, t < τ → u t < a * v t ∧ ‖liftGaps sk (B t) (u t) (v t)‖ < R

/-- Within a fixed ratio and state bound, the probability of reaching distance `d`
is controlled by the corrected logarithm. -/
theorem measure_distance_reaches_le
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (hq : 0 < q) (hsk : sk ^ 2 = q) (hρ : -2 < ρ)
    (hx : 0 < x) (hxy : x < y) (ha : a ∈ Ioo 0 1) (ha₀ : x / y < a)
    (hR₀ : ‖liftGaps sk 0 x y‖ < R) (hd : 0 < d) (hd₀ : d < y - x) (hdM : d < M)
    (hK : ∀ r ∈ Ioc 0 a, |exposureCorrector q (2 * (2 + ρ) / q) (2 * (4 + ρ - q) / q) a r| ≤ K)
    (hM : ∀ p ∈ Metric.closedBall (0 : OneMarkState) R, pointDistance 0 p ≤ M)
    (hpaths : ∀ᵐ ω ∂P, GapPathBefore sk ρ x y (B · ω) (u ω) (v ω) (τ ω)) :
    let α := 2 * (2 + ρ) / q
    let β := 2 * (4 + ρ - q) / q
    P {ω | WithinLandingBounds sk a R (B · ω) (u ω) (v ω) (τ ω) ∧
      ∃ t : ℝ≥0, t < τ ω ∧ v ω t - u ω t ≤ d} ≤
      ENNReal.ofReal ((-Real.log (y - x) + exposureCorrector q α β a (x / y) + Real.log M + K) /
        (Real.log M - Real.log d)) := by
  haveI := hB.isProbabilityMeasure'
  dsimp only
  let α := 2 * (2 + ρ) / q
  let β := 2 * (4 + ρ - q) / q
  let p₀ := liftGaps sk 0 x y
  let c (n : ℕ) : ℝ := x / ((n : ℝ) + 2)
  let Λ (n : ℕ) := tState sk ρ (c n) y (fun _ => x) B
  let E (n : ℕ) := {ω | pointDistance 0
    (statePath (Λ n) B (hitStop (Λ n) B (landingExit sk (c n) a d R) (n : ℝ≥0) ω) ω) ≤ d}
  let V := -Real.log (y - x) + exposureCorrector q α β a (x / y) + Real.log M + K
  let A := Real.log M - Real.log d
  have hy : 0 < y := hx.trans hxy
  have hcoin : ∀ n, 0 < c n := fun _ => div_pos hx (by positivity)
  have hA : 0 < A := sub_pos.2 (Real.log_lt_log hd hdM)
  have hE (n : ℕ) : P (E n) ≤ ENNReal.ofReal (V / A) := by
    have hn : c n < x := (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2 (by nlinarith)
    have h0 : p₀ ∉ landingExit sk (c n) a d R := by
      simp only [p₀, landingExit, mem_ofPred_eq, gapU_liftGaps, gapX_liftGaps, pointDistance_liftGaps,
        not_or, not_le]
      exact ⟨hn, (div_lt_iff₀ hy).1 ha₀, hd₀, hR₀⟩
    exact ofReal_le_bound hA (measure_distance_exit_le (N := (n : ℝ≥0)) hB hBc hB0 hq hsk hρ
      (hcoin n) ha hd hdM.le hK hM (by simpa only [p₀, liftGaps, mul_zero, add_zero] using h0))
  refine (measure_mono_ae ?_).trans (measure_eventually_mem_le hE)
  filter_upwards [hpaths] with ω hp hω
  obtain ⟨hbounds, t, ht, hreach⟩ := hω
  let f (s : ℝ≥0) := v ω s - u ω s - d
  have hu : ContinuousOn (fun s : ℝ≥0 => u ω s) (Icc 0 t) :=
    hp.force_cont.comp NNReal.continuous_coe.continuousOn
      (fun s hs => ⟨s.2, NNReal.coe_lt_coe.2 (hs.2.trans_lt ht)⟩)
  have hv : ContinuousOn (fun s : ℝ≥0 => v ω s) (Icc 0 t) :=
    hp.passive_cont.comp NNReal.continuous_coe.continuousOn
      (fun s hs => ⟨s.2, NNReal.coe_lt_coe.2 (hs.2.trans_lt ht)⟩)
  have hft : f t ≤ 0 := sub_nonpos.2 hreach
  obtain ⟨T, hTt, hT, hbefore⟩ := exists_first_nonpos ((hv.sub hu).sub continuousOn_const) hft
  have hTτ := hTt.trans_lt ht
  have hevR : ∀ᶠ _n : ℕ in atTop, ∀ s : ℝ≥0, s ≤ T → ‖liftGaps sk (B s ω) (u ω s) (v ω s)‖ < R :=
    .of_forall fun _ s hs => (hbounds s (hs.trans_lt hTτ)).2
  have he := hp.eventually_first_exit (hBc ω) hρ hTτ hcoin hevR
    (fun s hs => ⟨(hbounds s (hs.trans hTτ)).1, sub_pos.1 (hbefore s hs)⟩)
    (Or.inr (sub_nonpos.1 hT))
  filter_upwards [he] with n hn
  change pointDistance 0 (statePath (Λ n) B (hitStop (Λ n) B
    (landingExit sk (c n) a d R) (n : ℝ≥0) ω) ω) ≤ d
  rw [hn, pointDistance_liftGaps]
  exact sub_nonpos.1 hT

/-- With the uniform bounds in force, collapse of the distance has probability zero. -/
theorem measure_distance_collapses_eq_zero
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (hq : 0 < q) (hsk : sk ^ 2 = q) (hρ : -2 < ρ)
    (hx : 0 < x) (hxy : x < y) (ha : a ∈ Ioo 0 1) (ha₀ : x / y < a)
    (hR₀ : ‖liftGaps sk 0 x y‖ < R)
    (hpaths : ∀ᵐ ω ∂P, GapPathBefore sk ρ x y (B · ω) (u ω) (v ω) (τ ω)) :
    P {ω | WithinLandingBounds sk a R (B · ω) (u ω) (v ω) (τ ω) ∧
      ∀ d > 0, ∃ t : ℝ≥0, t < τ ω ∧ v ω t - u ω t ≤ d} = 0 := by
  let α := 2 * (2 + ρ) / q
  let β := 2 * (4 + ρ - q) / q
  have hα : 0 < α := div_pos (mul_pos (by norm_num) (by linarith)) hq
  obtain ⟨K, hK⟩ := exposureCorrector_bounded (β := β) hq hα ha
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : OneMarkState) R).exists_bound_of_continuousOn
    continuous_pointDistance.continuousOn
  let M := max 1 M₀
  have hM : ∀ p ∈ Metric.closedBall (0 : OneMarkState) R, pointDistance 0 p ≤ M := fun p hp =>
    (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hM₀ p hp :
      |pointDistance 0 p| ≤ M₀).trans (le_max_right 1 M₀))
  have hMpos : 0 < M := zero_lt_one.trans_le (le_max_left 1 M₀)
  let V := -Real.log (y - x) + exposureCorrector q α β a (x / y) + Real.log M + K
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hε' : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
  let b := max V 0 / ε + 1
  let d := min ((y - x) / 2) (M * Real.exp (-b))
  have hb : 0 < b := by dsimp [b]; positivity
  have hd : 0 < d := lt_min (by linarith) (mul_pos hMpos (Real.exp_pos _))
  have hd₀ : d < y - x := (min_le_left _ _).trans_lt (by linarith)
  have he : Real.exp (-b) < 1 := by rw [← Real.exp_zero, Real.exp_lt_exp]; linarith
  have hdM : d < M := (min_le_right _ _).trans_lt (mul_lt_of_lt_one_right hMpos he)
  have hlog : Real.log d ≤ Real.log M - b := by
    have h := Real.log_le_log hd (min_le_right ((y - x) / 2) (M * Real.exp (-b)))
    rw [Real.log_mul hMpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    linarith
  have hVbound : V / (Real.log M - Real.log d) ≤ ε := by
    rw [div_le_iff₀ (sub_pos.2 (Real.log_lt_log hd hdM))]
    have h₁ : V / (ε : ℝ) ≤ b := by
      exact (div_le_div_of_nonneg_right (le_max_left V 0) hε'.le).trans (le_add_of_nonneg_right zero_le_one)
    calc
      V ≤ b * (ε : ℝ) := (div_le_iff₀ hε').1 h₁
      _ ≤ (Real.log M - Real.log d) * (ε : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hlog]) hε'.le
      _ = (ε : ℝ) * (Real.log M - Real.log d) := mul_comm _ _
  have hreach := measure_distance_reaches_le hB hBc hB0 hq hsk hρ hx hxy ha ha₀ hR₀ hd hd₀ hdM hK hM hpaths
  have hsub : {ω | WithinLandingBounds sk a R (B · ω) (u ω) (v ω) (τ ω) ∧
      ∀ d > 0, ∃ t : ℝ≥0, t < τ ω ∧ v ω t - u ω t ≤ d} ⊆
      {ω | WithinLandingBounds sk a R (B · ω) (u ω) (v ω) (τ ω) ∧
        ∃ t : ℝ≥0, t < τ ω ∧ v ω t - u ω t ≤ d} := fun _ hω => ⟨hω.1, hω.2 d hd⟩
  exact (measure_mono hsub).trans (hreach.trans (by simpa using ENNReal.ofReal_le_ofReal hVbound))

/-- If the one-mark state stays bounded up to contact, the distance from the force
point to the passive point stays strictly positive in the low-weight regime. -/
theorem ae_distance_bounded
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (hq : 0 < q) (hsk : sk ^ 2 = q) (hρ : -2 < ρ)
    (hx : 0 < x) (hxy : x < y) (hcritical : ρ ≤ q / 2 - 4)
    (hpaths : ∀ᵐ ω ∂P, GapPathBefore sk ρ x y (B · ω) (u ω) (v ω) (τ ω))
    (hbounds : ∀ᵐ ω ∂P, ∃ R : ℝ, ∀ t : ℝ≥0, t < τ ω →
      ‖liftGaps sk (B t ω) (u ω t) (v ω t)‖ ≤ R) :
    ∀ᵐ ω ∂P, ∃ d > 0, ∀ t : ℝ≥0, t < τ ω → d ≤ v ω t - u ω t := by
  let S (p : ℚ × ℕ) := {ω | (p.1 : ℝ) ∈ Ioo (x / y) 1 ∧ ‖liftGaps sk 0 x y‖ < (p.2 : ℝ) ∧
    WithinLandingBounds sk p.1 p.2 (B · ω) (u ω) (v ω) (τ ω) ∧
      ∀ d > 0, ∃ t : ℝ≥0, t < τ ω ∧ v ω t - u ω t ≤ d}
  have hS (p : ℚ × ℕ) : P (S p) = 0 := by
    by_cases hp : (p.1 : ℝ) ∈ Ioo (x / y) 1 ∧ ‖liftGaps sk 0 x y‖ < (p.2 : ℝ)
    · have hpos : 0 < x / y := div_pos hx (hx.trans hxy)
      have ha : (p.1 : ℝ) ∈ Ioo 0 1 := ⟨hpos.trans hp.1.1, hp.1.2⟩
      exact measure_mono_null (fun _ hω => hω.2.2)
        (measure_distance_collapses_eq_zero hB hBc hB0 hq hsk hρ hx hxy ha hp.1.1 hp.2 hpaths)
    · have he : S p = ∅ := eq_empty_iff_forall_notMem.2 fun _ hω => hp ⟨hω.1, hω.2.1⟩
      rw [he, measure_empty]
  have hnull : P (⋃ p, S p) = 0 := measure_iUnion_null_iff.2 hS
  filter_upwards [ae_ratio_bounded hB hBc hB0 hq hsk hρ hx hxy hcritical hpaths,
    hbounds, hpaths, measure_eq_zero_iff_ae_notMem.1 hnull] with ω ha hR hp hnot
  obtain ⟨a₀, ha₀, ha⟩ := ha
  obtain ⟨a, h₁, h₂⟩ := exists_rat_btwn ha₀.2
  obtain ⟨R, hR⟩ := hR
  obtain ⟨n, hn⟩ := exists_nat_gt (max R ‖liftGaps sk 0 x y‖)
  have hwin : WithinLandingBounds sk a n (B · ω) (u ω) (v ω) (τ ω) := by
    intro t ht
    have ht' : (t : ℝ) ∈ Ico (0 : ℝ) (τ ω : ℝ) := ⟨t.2, NNReal.coe_lt_coe.2 ht⟩
    have hpos := hp.ordered t ht'
    exact ⟨(div_lt_iff₀ (hpos.1.trans hpos.2)).1 ((ha t ht).trans h₁),
      (hR t ht).trans_lt ((le_max_left _ _).trans_lt hn)⟩
  have hnon : ¬ (∀ d > 0, ∃ t : ℝ≥0, t < τ ω ∧ v ω t - u ω t ≤ d) := fun h =>
    hnot (mem_iUnion.2 ⟨(a, n), ⟨⟨ha₀.1.trans h₁, h₂⟩,
      (le_max_right _ _).trans_lt hn, hwin, h⟩⟩)
  push Not at hnon
  obtain ⟨d, hd, hgap⟩ := hnon
  exact ⟨d, hd, fun t ht => (hgap t ht).le⟩

end IGBlueprint.Lib.N2_4
