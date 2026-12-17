import IGBlueprint.Lib.N2_4GapPath
import IGBlueprint.Lib.N2_4LocalHit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_4

open InteractingSLE InteractingSLE.Aux25

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {q ρ sk x y a : ℝ} {τ : Ω → ℝ≥0} {u v : Ω → ℝ → ℝ}

theorem ofReal_le_bound {A V : ℝ} {S : Set Ω} [IsFiniteMeasure P] (hA : 0 < A)
    (h : A * P.real S ≤ V) : P S ≤ ENNReal.ofReal (V / A) := by
  have h' : P.real S ≤ V / A := (le_div_iff₀ hA).2 (by simpa only [mul_comm] using h)
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P S)] using ENNReal.ofReal_le_ofReal h'

/-- Before contact, the probability of reaching a given ratio is bounded by the scale
at the initial ratio divided by the scale at the barrier. -/
theorem measure_ratio_reaches_le
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (hq : 0 < q) (hsk : sk ^ 2 = q) (hρ : -2 < ρ)
    (hx : 0 < x) (hxy : x < y) (ha : a ∈ Ioo 0 1) (ha₀ : x / y < a)
    (hα : 2 * (2 + ρ) / q < 1)
    (hA : 0 < scaleFromZero (2 * (2 + ρ) / q) (2 * (4 + ρ - q) / q) a)
    (hpaths : ∀ᵐ ω ∂P, GapPathBefore sk ρ x y (B · ω) (u ω) (v ω) (τ ω)) :
    let α := 2 * (2 + ρ) / q
    let β := 2 * (4 + ρ - q) / q
    P {ω | ∃ t : ℝ≥0, t < τ ω ∧ a ≤ u ω t / v ω t} ≤
      ENNReal.ofReal (scaleFromZero α β (x / y) / scaleFromZero α β a) := by
  haveI := hB.isProbabilityMeasure'
  dsimp only
  let α := 2 * (2 + ρ) / q
  let β := 2 * (4 + ρ - q) / q
  let p₀ := liftGaps sk 0 x y
  let R (n : ℕ) : ℝ := ‖p₀‖ + (n : ℝ) + 1
  let c (n : ℕ) : ℝ := x / ((n : ℝ) + 2)
  let Λ (n : ℕ) := tState sk ρ (c n) y (fun _ => x) B
  let E (n : ℕ) := {ω | a ≤ gapRatio sk 0
    (statePath (Λ n) B (hitStop (Λ n) B (landingExit sk (c n) a 0 (R n)) (n : ℝ≥0) ω) ω)}
  have hy : 0 < y := hx.trans hxy
  have hcoin : ∀ n, 0 < c n := fun _ => div_pos hx (by positivity)
  have hE (n : ℕ) : P (E n) ≤ ENNReal.ofReal (scaleFromZero α β (x / y) / scaleFromZero α β a) := by
    have hn : c n < x := (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2 (by nlinarith)
    have h0 : p₀ ∉ landingExit sk (c n) a 0 (R n) := by
      simp only [p₀, landingExit, mem_ofPred_eq, gapU_liftGaps, gapX_liftGaps, pointDistance_liftGaps,
        not_or, not_le]
      exact ⟨hn, (div_lt_iff₀ hy).1 ha₀, sub_pos.2 hxy,
        by dsimp [R]; linarith only [Nat.cast_nonneg (α := ℝ) n]⟩
    exact ofReal_le_bound hA (measure_scale_exit_le (N := (n : ℝ≥0)) hB hBc hB0 hq hsk hρ
      (hcoin n) ha hα (by simpa only [p₀, liftGaps, mul_zero, add_zero] using h0))
  refine (measure_mono_ae ?_).trans (measure_eventually_mem_le hE)
  filter_upwards [hpaths] with ω hp hω
  obtain ⟨t, ht, hreach⟩ := hω
  let f (s : ℝ≥0) := a * v ω s - u ω s
  have hu : ContinuousOn (fun s : ℝ≥0 => u ω s) (Icc 0 t) :=
    hp.force_cont.comp NNReal.continuous_coe.continuousOn
      (fun s hs => ⟨s.2, NNReal.coe_lt_coe.2 (hs.2.trans_lt ht)⟩)
  have hv : ContinuousOn (fun s : ℝ≥0 => v ω s) (Icc 0 t) :=
    hp.passive_cont.comp NNReal.continuous_coe.continuousOn
      (fun s hs => ⟨s.2, NNReal.coe_lt_coe.2 (hs.2.trans_lt ht)⟩)
  have hvt := hp.ordered t ⟨t.2, NNReal.coe_lt_coe.2 ht⟩
  have hft : f t ≤ 0 := sub_nonpos.2 ((le_div_iff₀ (hvt.1.trans hvt.2)).1 hreach)
  obtain ⟨T, hTt, hT, hbefore⟩ := exists_first_nonpos ((continuousOn_const.mul hv).sub hu) hft
  have hTτ := hTt.trans_lt ht
  obtain ⟨-, R₀, hR₀⟩ := hp.compact_bounds (hBc ω) hTτ
  have hR : Tendsto R atTop atTop := by
    simpa only [R, add_assoc, add_comm, add_left_comm] using
      tendsto_atTop_add_const_right atTop (‖p₀‖ + 1) tendsto_natCast_atTop_atTop
  have hevR : ∀ᶠ n : ℕ in atTop, ∀ s : ℝ≥0, s ≤ T → ‖liftGaps sk (B s ω) (u ω s) (v ω s)‖ < R n :=
    (hR.eventually (eventually_gt_atTop R₀)).mono fun _ hn s hs => (hR₀ s hs).trans_lt hn
  have he := hp.eventually_first_exit (hBc ω) hρ hTτ hcoin hevR
    (fun s hs => ⟨sub_pos.1 (hbefore s hs), sub_pos.2
      (hp.ordered s ⟨s.2, NNReal.coe_lt_coe.2 (hs.trans hTτ)⟩).2⟩)
    (Or.inl (sub_nonpos.1 hT))
  filter_upwards [he] with n hn
  change a ≤ gapRatio sk 0 (statePath (Λ n) B (hitStop (Λ n) B
    (landingExit sk (c n) a 0 (R n)) (n : ℝ≥0) ω) ω)
  rw [hn, gapRatio, gapU_liftGaps, gapX_liftGaps]
  have hvT := hp.ordered T ⟨T.2, NNReal.coe_lt_coe.2 hTτ⟩
  exact (le_div_iff₀ (hvT.1.trans hvT.2)).2 (sub_nonpos.1 hT)

/-- At or below the critical force weight, the force/passive ratio is almost surely
bounded away from one throughout the interval before contact. -/
theorem ae_ratio_bounded
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (hq : 0 < q) (hsk : sk ^ 2 = q) (hρ : -2 < ρ)
    (hx : 0 < x) (hxy : x < y) (hcritical : ρ ≤ q / 2 - 4)
    (hpaths : ∀ᵐ ω ∂P, GapPathBefore sk ρ x y (B · ω) (u ω) (v ω) (τ ω)) :
    ∀ᵐ ω ∂P, ∃ a ∈ Ioo (x / y) 1, ∀ t : ℝ≥0, t < τ ω → u ω t / v ω t < a := by
  let α := 2 * (2 + ρ) / q
  let β := 2 * (4 + ρ - q) / q
  have hα : α ∈ Ico 0 1 := by
    refine ⟨div_nonneg (mul_nonneg (by norm_num) (by linarith)) hq.le, (div_lt_iff₀ hq).2 ?_⟩
    linarith
  have hβ : β ≤ -1 := (div_le_iff₀ hq).2 (by linarith)
  have hy := hx.trans hxy
  have hr₀ : x / y ∈ Ioo 0 1 := ⟨div_pos hx hy, (div_lt_one hy).2 hxy⟩
  let V := scaleFromZero α β (x / y)
  have hV : 0 ≤ V := scaleFromZero_nonneg (Ioo_subset_Icc_self hr₀)
  let S := {ω | ¬ ∃ a ∈ Ioo (x / y) 1, ∀ t : ℝ≥0, t < τ ω → u ω t / v ω t < a}
  have hzero : P S = 0 := by
    apply le_antisymm _ bot_le
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have hε' : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
    obtain ⟨b, hb, hlarge⟩ := exists_le_scaleFromZero hα hβ (V / ε + 1)
    let a := (1 + max b (x / y)) / 2
    have hmax : max b (x / y) < 1 := max_lt hb.2 hr₀.2
    have hab : b ≤ a := by dsimp [a]; linarith [le_max_left b (x / y)]
    have ha₀ : x / y < a := by dsimp [a]; linarith [le_max_right b (x / y)]
    have ha : a ∈ Ioo 0 1 := ⟨hr₀.1.trans ha₀, by dsimp [a]; linarith⟩
    have hA := hlarge.trans (scaleFromZero_le_scaleFromZero hα.2 hb ha hab)
    have hA₀ : 0 < scaleFromZero α β a :=
      lt_of_lt_of_le (by linarith [div_nonneg hV hε'.le]) hA
    have hmeasure := measure_ratio_reaches_le (a := a) hB hBc hB0 hq hsk hρ hx hxy
      ha ha₀ hα.2 hA₀ hpaths
    have hsub : S ⊆ {ω | ∃ t : ℝ≥0, t < τ ω ∧ a ≤ u ω t / v ω t} := by
      intro ω hω
      by_contra hnone
      change ¬ ∃ t : ℝ≥0, t < τ ω ∧ a ≤ u ω t / v ω t at hnone
      push Not at hnone
      exact hω ⟨a, ⟨ha₀, ha.2⟩, hnone⟩
    have hbnd : V / scaleFromZero α β a ≤ ε := by
      rw [div_le_iff₀ hA₀]
      have h₁ : V / (ε : ℝ) ≤ scaleFromZero α β a := le_trans (le_add_of_nonneg_right zero_le_one) hA
      rw [div_le_iff₀ hε'] at h₁
      simpa only [mul_comm] using h₁
    exact (measure_mono hsub).trans (hmeasure.trans (by simpa using ENNReal.ofReal_le_ofReal hbnd))
  exact (measure_eq_zero_iff_ae_notMem.1 hzero).mono fun _ h => not_not.1 h

end IGBlueprint.Lib.N2_4
