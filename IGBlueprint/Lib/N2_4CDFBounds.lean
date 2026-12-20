import IGBlueprint.Lib.N2_4CDFExit

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N2_4
open InteractingSLE InteractingSLE.Aux25

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {q ρ sk x y a b : ℝ}
  {τ : Ω → ℝ≥0} {u v : Ω → ℝ → ℝ} {E : Set Ω}

/-- A point swallowed at contact must have crossed every fixed upper barrier
for the force to passive ratio. This implication holds almost surely. -/
theorem measure_collapse_le
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (hq : 0 < q) (hsk : sk ^ 2 = q)
    (hx : 0 < x) (hxy : x < y)
    (hα : 2 * (2 + ρ) / q < 1)
    (hpaths : ∀ᵐ ω ∂P, GapPathBefore sk ρ x y (B · ω) (u ω) (v ω) (τ ω))
    (hbounds : ∀ᵐ ω ∂P, ∃ R : ℝ, ∀ t : ℝ≥0, t < τ ω →
      ‖liftGaps sk (B t ω) (u ω t) (v ω t)‖ ≤ R)
    (he : ∀ᵐ ω ∂P, ω ∈ E ↔ ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ≥0, t < τ ω → d ≤ v ω t - u ω t)
    (ha : a ∈ Ioo 0 1) (ha₀ : x / y < a)
    (hA : 0 < scaleFromZero (2 * (2 + ρ) / q) (2 * (4 + ρ - q) / q) a) :
    let α := 2 * (2 + ρ) / q
    let β := 2 * (4 + ρ - q) / q
    P Eᶜ ≤ ENNReal.ofReal (scaleFromZero α β (x / y) / scaleFromZero α β a) := by
  refine le_trans (measure_mono_ae ?_)
    (measure_ratio_reaches_le hB hBc hB0 hq hsk hx hxy ha ha₀ hα hA hpaths)
  have hn (n : ℕ) : ∀ᵐ ω ∂P,
      WithinLandingBounds sk a (‖liftGaps sk 0 x y‖ + n + 1) (B · ω) (u ω) (v ω) (τ ω) →
        ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ≥0, t < τ ω → d ≤ v ω t - u ω t := by
    have hz := measure_distance_collapses_eq_zero hα hB hBc hB0 hq hsk hx hxy ha ha₀
      (show ‖liftGaps sk 0 x y‖ < ‖liftGaps sk 0 x y‖ + n + 1 by linarith [Nat.cast_nonneg (α := ℝ) n])
      hpaths
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with ω hω hw
    by_contra! hbad
    exact hω ⟨hw,fun d hd => by
      obtain ⟨t,ht,h⟩ := hbad d hd
      exact ⟨t,ht,h.le⟩⟩
  filter_upwards [hpaths,hbounds,he,ae_all_iff.2 hn] with ω hp hb hs hω hne
  by_contra hnone
  change ¬ ∃ t : ℝ≥0, t < τ ω ∧ a ≤ u ω t / v ω t at hnone
  push Not at hnone
  obtain ⟨R,hR⟩ := hb
  obtain ⟨n,hn'⟩ := exists_nat_gt R
  refine hne (hs.2 (hω n ?_))
  intro t ht
  have hpos := hp.ordered t ⟨t.2,NNReal.coe_lt_coe.2 ht⟩
  exact ⟨(div_lt_iff₀ (hpos.1.trans hpos.2)).1 (hnone t ht),
    (hR t ht).trans_lt (by linarith [norm_nonneg (liftGaps sk 0 x y)])⟩

/-- At an exposed point the terminal ratio converges to zero along the cutoffs. -/
theorem measure_separated_le
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (hq : 0 < q) (hsk : sk ^ 2 = q)
    (hx : 0 < x) (hxy : x < y)
    (hα : 2 * (2 + ρ) / q < 1) (hβ : -1 < 2 * (4 + ρ - q) / q)
    (hpaths : ∀ᵐ ω ∂P, GapPathBefore sk ρ x y (B · ω) (u ω) (v ω) (τ ω))
    (hbounds : ∀ᵐ ω ∂P, ∃ R : ℝ, ∀ t : ℝ≥0, t < τ ω →
      ‖liftGaps sk (B t ω) (u ω t) (v ω t)‖ ≤ R)
    (he : ∀ᵐ ω ∂P, ω ∈ E ↔ ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ≥0, t < τ ω → d ≤ v ω t - u ω t)
    (hu : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 => u ω t) ∧ u ω (τ ω) = 0)
    (hb : b ∈ Ioo 0 1)
    (hA : 0 < scaleMass (2 * (2 + ρ) / q) (2 * (4 + ρ - q) / q) -
      scaleFromZero (2 * (2 + ρ) / q) (2 * (4 + ρ - q) / q) b) :
    let α := 2 * (2 + ρ) / q
    let β := 2 * (4 + ρ - q) / q
    P E ≤ ENNReal.ofReal ((scaleMass α β - scaleFromZero α β (x / y)) /
      (scaleMass α β - scaleFromZero α β b)) := by
  haveI := hB.isProbabilityMeasure'
  let α := 2 * (2 + ρ) / q
  let β := 2 * (4 + ρ - q) / q
  let R (n : ℕ) := ‖liftGaps sk 0 x y‖ + (n : ℝ) + 1
  let c (n : ℕ) := x / ((n : ℝ) + 2)
  let a (n : ℕ) := 1 - (1 - x/y) / ((n : ℝ) + 2)
  let Λ (n : ℕ) := pairState sk ρ (c n) y x B
  let L (n : ℕ) := {ω | gapRatio sk 0
    (statePath (Λ n) B (hitStop (Λ n) B (landingExit sk (c n) (a n) 0 (R n)) (n : ℝ≥0) ω) ω) ≤ b}
  have hy := hx.trans hxy
  have hr : x / y ∈ Ioo 0 1 := ⟨div_pos hx hy,(div_lt_one hy).2 hxy⟩
  have hcut (n : ℕ) (z : ℝ) (hz : 0 < z) : z / (n + 2 : ℝ) ∈ Ioo 0 z :=
    ⟨by positivity,(div_lt_iff₀ (by positivity)).2 (by nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hL (n : ℕ) : P (L n) ≤ ENNReal.ofReal ((scaleMass α β - scaleFromZero α β (x/y)) /
      (scaleMass α β - scaleFromZero α β b)) := by
    have hd := hcut n _ (sub_pos.2 hr.2)
    have ha₀ : x/y < a n := by unfold a; linarith [hd.2]
    have ha : a n ∈ Ioo 0 1 := ⟨hr.1.trans ha₀,sub_lt_self _ hd.1⟩
    have h0 : liftGaps sk 0 x y ∉ landingExit sk (c n) (a n) 0 (R n) := by
      simp only [landingExit, mem_ofPred_eq, gapU_liftGaps, gapX_liftGaps, pointDistance_liftGaps,
        not_or, not_le]
      exact ⟨(hcut n x hx).2,(div_lt_iff₀ hy).1 ha₀,sub_pos.2 hxy,
        by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    exact ofReal_le_bound hA (measure_low_exit_le (N := (n : ℝ≥0)) hb hβ hB hBc hB0 hq hsk
      (hcut n x hx).1 ha hα (by simpa only [liftGaps,mul_zero,add_zero] using h0))
  refine le_trans (measure_mono_ae ?_) (measure_eventually_mem_le hL)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
    exact tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hc : Tendsto c atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have ha : Tendsto a atTop (𝓝 1) := by
    simpa [a] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := 1-x/y)).div_atTop ht)
  have hR : Tendsto R atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    unfold R
    linarith [norm_nonneg (liftGaps sk 0 x y)]
  filter_upwards [hpaths,hbounds,hu,he] with ω hp hM huc he' hω
  exact eventually_low_exit hp (hBc ω) huc.1 huc.2 hM (he'.1 hω) ha hR hc
    (fun n => hcut n x hx) hb.1

end IGBlueprint.Lib.N2_4
