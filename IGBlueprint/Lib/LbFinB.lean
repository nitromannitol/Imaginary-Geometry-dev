import IGBlueprint.Lib.LbFin

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Exponential tails of the level delays

`levelBounds_tail`: for `q > 0`, `ρ > -2` and a level `b ∈ (0, 2π)` there are `C, c > 0` with
`OneRadial q ρ μ w x {t ≤ delay oneGap b} ≤ C e^{-c t}` for all starts `x ∈ [0, 2π]`, all `w`
and all `t` (the first half of `LevelBounds`). -/

namespace IGBlueprint.Lib.LbFin

open IGBlueprint IGBlueprint.Lib.LbHit IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw
  IGBlueprint.Lib.OneUnique InteractingSLE

section Omega

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}

theorem radProc_of_mem {ω : Ω} (hω : ω ∈ Gd q ρ μ x B P) :
    radProc q ρ μ w x B ω = build w x (gapPath q ρ μ x B ω) := by
  simp only [radProc, if_pos (good_of_mem hω).1]

theorem preimage_stayS_subset (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    (hρ : -2 < ρ) {b s b2 : ℝ} (hxb : s * (x - b) < 0) (hbb : s * (b - b2) < 0) (t : ℝ≥0) :
    radProc q ρ μ w x B ⁻¹' stayS x b s t ⊆
      {ω | ω ∈ Gd q ρ μ x B P ∧ ∀ u ≤ t, s * (Xg q ρ μ x B P u ω - b2) < 0} ∪
        (Gd q ρ μ x B P)ᶜ := by
  intro ω hω
  by_cases hg : ω ∈ Gd q ρ μ x B P
  · refine Or.inl ⟨hg, fun u hu => ?_⟩
    have hgg := goodGap_of_mem (P := P) (μ := μ) hBc hρ hg
    have hG0 : gapPath q ρ μ x B ω 0 = x := goodGap_zero hgg (hB0 ω)
    simp only [mem_preimage, radProc_of_mem (w := w) hg] at hω
    rcases hω with hc | h0 | hq
    · exact absurd (continuous_build hgg.1 hgg.2.2.1) hc
    · simp only [mem_setOf_eq, oneGap_build] at h0
      exact absurd hG0 h0
    · simp only [mem_iInter, mem_setOf_eq, oneGap_build] at hq
      have h1 := side_of_rat hgg.1 hG0 hxb (fun r hr => hq r hr) hu
      rw [Xg_of_mem hg]
      linarith
  · exact Or.inr hg

theorem preimage_start_subset (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    (hρ : -2 < ρ) :
    radProc q ρ μ w x B ⁻¹' {r | r.oneGap 0 ≠ x} ⊆ (Gd q ρ μ x B P)ᶜ := by
  intro ω hω hg
  have hgg := goodGap_of_mem (P := P) (μ := μ) hBc hρ hg
  simp only [mem_preimage, mem_setOf_eq, radProc_of_mem (w := w) hg, oneGap_build] at hω
  exact hω (goodGap_zero hgg (hB0 ω))

end Omega

/-- **Exponential tails of the delay to an interior level** (first half of `LevelBounds`). -/
theorem levelBounds_tail {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {b : ℝ}
    (hb : b ∈ Ioo 0 (2 * π)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x ∈ Icc (0 : ℝ) (2 * π), ∀ w : ℝ, ∀ t : ℝ≥0,
      (OneRadial q ρ μ w x).real {r | (t : ℝ≥0∞) ≤ delay r.oneGap b} ≤
        C * Real.exp (-c * t) := by
  set κ := (ρ + 2) / 2
  set m := q * μ
  set e := -Real.sqrt q
  have he : e ≠ 0 := neg_ne_zero.2 (Real.sqrt_ne_zero'.2 hq)
  obtain ⟨bp, hbpdef⟩ : ∃ bp : ℝ, bp = (b + 2 * π) / 2 := ⟨_, rfl⟩
  obtain ⟨bm, hbmdef⟩ : ∃ bm : ℝ, bm = b / 2 := ⟨_, rfl⟩
  have hbp : bp ∈ Ioo 0 (2 * π) := ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2]⟩
  have hbm : bm ∈ Ioo 0 (2 * π) := ⟨by linarith [hb.1], by linarith [hb.2, Real.pi_pos]⟩
  set Ap := lyA κ m e 1 bp
  set θp := lyθ κ m e 1 bp
  set Am := lyA κ m e (-1) bm
  set θm := lyθ κ m e (-1) bm
  have hAp : 1 ≤ Ap := by
    simp only [Ap, lyA]; linarith [Real.exp_pos (2 * π * lyLam κ m e 1 bp)]
  have hAm : 1 ≤ Am := by
    simp only [Am, lyA]; linarith [Real.exp_pos (2 * π * lyLam κ m e (-1) bm)]
  refine ⟨max Ap Am, min θp θm, lt_of_lt_of_le one_pos (hAp.trans (le_max_left _ _)),
    lt_min (lyθ_pos he) (lyθ_pos he),
    fun x hx w t => ?_⟩
  obtain ⟨Ω, mΩ, P, hP, B, hB, hBm, hBc, hB0⟩ := exists_goodBM
  have hf := measurable_radProc (q := q) (μ := μ) (w := w) (x := x) hBm hBc hρ
  have hH := lbHyp (q := q) (μ := μ) hB hBm hBc hB0 hρ hx
  have hnull := measure_compl_Gd (q := q) (μ := μ) hB hBm hBc hρ hx
  rw [OneRadial, radial_eq_map hρ hx hB hBm hBc hB0]
  have hc0 : 0 ≤ min θp θm := (lt_min (lyθ_pos he) (lyθ_pos he)).le
  have hC0 : 0 ≤ max Ap Am := by positivity
  have key : ∀ s b2 : ℝ, (s = 1 ∨ s = -1) → b2 ∈ Ioo 0 (2 * π) → s * (x - b) < 0 →
      s * (b - b2) < 0 →
      (P.map (radProc q ρ μ w x B)).real {r | (t : ℝ≥0∞) ≤ delay r.oneGap b} ≤
        lyA κ m e s b2 * Real.exp (-(lyθ κ m e s b2 * t)) := by
    intro s b2 hs hb2 hxb hbb
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hxs : s * (x - b2) ≤ 0 := by nlinarith
    have hstay := hH.measure_stay_le he hs hb2 hxs t
    calc (P.map (radProc q ρ μ w x B)).real {r | (t : ℝ≥0∞) ≤ delay r.oneGap b}
        ≤ (P.map (radProc q ρ μ w x B)).real (stayS x b s t) :=
          measureReal_mono (delay_subset_stayS hs0 hxb t) (measure_ne_top _ _)
      _ = P.real (radProc q ρ μ w x B ⁻¹' stayS x b s t) := by
          simp only [measureReal_def]
          rw [Measure.map_apply hf (measurableSet_stayS x b s t)]
      _ ≤ P.real ({ω | ω ∈ Gd q ρ μ x B P ∧ ∀ u ≤ t,
            s * (Xg q ρ μ x B P u ω - b2) < 0} ∪ (Gd q ρ μ x B P)ᶜ) :=
          measureReal_mono (preimage_stayS_subset hBc hB0 hρ hxb hbb t) (measure_ne_top _ _)
      _ ≤ P.real {ω | ω ∈ Gd q ρ μ x B P ∧ ∀ u ≤ t, s * (Xg q ρ μ x B P u ω - b2) < 0} +
            P.real (Gd q ρ μ x B P)ᶜ := measureReal_union_le _ _
      _ = P.real {ω | ω ∈ Gd q ρ μ x B P ∧ ∀ u ≤ t, s * (Xg q ρ μ x B P u ω - b2) < 0} := by
          rw [measureReal_def (s := (Gd q ρ μ x B P)ᶜ), hnull, ENNReal.toReal_zero, add_zero]
      _ ≤ lyA κ m e s b2 * Real.exp (-(lyθ κ m e s b2 * t)) :=
          ENNReal.toReal_le_of_le_ofReal
            (mul_pos (lyA_pos κ m e s b2) (Real.exp_pos _)).le hstay
  have fin : ∀ s b2 : ℝ, lyA κ m e s b2 ≤ max Ap Am → min θp θm ≤ lyθ κ m e s b2 →
      lyA κ m e s b2 * Real.exp (-(lyθ κ m e s b2 * t)) ≤
        max Ap Am * Real.exp (-min θp θm * t) := by
    intro s b2 hA hθ
    refine mul_le_mul hA (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hC0
    have := mul_le_mul_of_nonneg_right hθ t.coe_nonneg
    linarith
  rcases lt_trichotomy x b with hxb | hxb | hxb
  · exact (key 1 bp (Or.inl rfl) hbp (by linarith) (by linarith [hb.2])).trans
      (fin 1 bp (le_max_left _ _) (min_le_left _ _))
  · by_cases ht : t = 0
    · subst ht
      have hu : (P.map (radProc q ρ μ w x B)) univ = 1 := by
        rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]
      have h1 : (P.map (radProc q ρ μ w x B)).real {r | ((0 : ℝ≥0) : ℝ≥0∞) ≤ delay r.oneGap b}
          ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
            (by rw [ENNReal.ofReal_one, ← hu]; exact measure_mono (subset_univ _))
      simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one]
      exact h1.trans (hAp.trans (le_max_left _ _))
    · have htpos : 0 < t := pos_iff_ne_zero.2 ht
      have hsub := delay_subset_start (x := b) htpos
      rw [← hxb] at hsub
      have h0 : (P.map (radProc q ρ μ w x B)) {r | r.oneGap 0 ≠ x} = 0 := by
        have hms : MeasurableSet {r : Radial | r.oneGap 0 ≠ x} :=
          (measurableSet_singleton x).compl.preimage (measurable_oneGap 0)
        rw [Measure.map_apply hf hms]
        exact measure_mono_null (preimage_start_subset hBc hB0 hρ) hnull
      have : (P.map (radProc q ρ μ w x B)).real {r | (t : ℝ≥0∞) ≤ delay r.oneGap b} = 0 := by
        rw [measureReal_def, measure_mono_null (by rw [← hxb]; exact hsub) h0,
          ENNReal.toReal_zero]
      rw [this]
      positivity
  · exact (key (-1) bm (Or.inr rfl) hbm (by linarith) (by linarith [hb.1])).trans
      (fin (-1) bm (le_max_right _ _) (min_le_right _ _))

end IGBlueprint.Lib.LbFin
