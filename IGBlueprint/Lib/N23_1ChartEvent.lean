import IGBlueprint.Lib.N23_1ChartPolarity
import IGBlueprint.Lib.ChartFinB

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The actual canonical chordal window avoids the given initially chosen real value. -/
def CanonWPolarity (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w : ℝ≥0 → Ω → ℝ) (Y : Ω → ℝ) (ω : Ω) : Prop :=
  Y ω ≠ 0 → ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
    (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
    ∃ η' : ℝ → ℂ,
      IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
        (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
      ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      ∀ v ∈ Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0), η' v ≠ (Y ω : ℂ)

section Win

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {w g β : ℝ≥0 → Ω → ℝ} {Gd : Set Ω}

/-- Normalize the actual force position on an initial-measurable event,
remove the bounded drift, and apply the strict initial-observation polarity. -/
theorem ae_canonW_polarity_event (hq : flowing q) (hε : 0 < p.ε) (hε4 : 4 * p.ε ≤ π) (hρ : -2 < ρ)
    (hcap : 0 < cap) (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω)) (hβ0 : ∀ ω, β 0 ω = 0)
    (hGd : MeasurableSet[𝓗 0] Gd)
    (hpath : ∀ ω ∈ Gd, GoodPath q μ ρ (rp w ω) (rp g ω) (rp β ω))
    (hgap : ∀ ω ∈ Gd, ∀ T : ℝ, 0 ≤ T → GapOn (rp w ω) (rp g ω) T)
    {Y : Ω → ℝ} (hY : Measurable[𝓗 0] Y)
    (m : ℕ) (side : Bool) (xv : ℝ) (hxv : if side then 0 ≤ xv else xv ≤ 0) :
    ∀ᵐ ω ∂P, ω ∈ EvW p w g Gd m side xv → CanonWPolarity p cap (a0F p w g) w Y ω := by
  have hεπ : p.ε < π := by linarith
  set E := EvW p w g Gd m side xv with hEdef
  have hE0 : MeasurableSet[𝓗 0] E := measurableSet_EvW hε hεπ hwm hgm hGd m side xv
  have hEm : MeasurableSet E := 𝓗.le 0 _ hE0
  obtain ⟨Q, hQ, βt, hβt, hβtc, hgir⟩ := ChartGirs.exists_girsanov hβ hβc
    (Y := Yt p w) (measurable_Yt hwm hwc hε hεπ) (continuous_Yt hwc hε hεπ)
    (continuous_thG (q := q) (μ := μ) (ρ := ρ) hε hεπ) (abs_thG_le hq.1 hε hεπ) cap
  haveI : IsProbabilityMeasure Q := hQ.isProb
  by_cases hQE : Q E = 0
  · have hPE : P E = 0 := hQ.ac' hQE
    have : ∀ᵐ ω ∂P, ω ∉ E := measure_eq_zero_iff_ae_notMem.1 hPE
    filter_upwards [this] with ω hω h using absurd h hω
  refine hQ.ac'.ae_le (ae_of_cond hEm ?_)
  haveI : IsProbabilityMeasure (Q[|E]) := cond_isProbabilityMeasure hQE
  have hBc := AuditFix.Markov.isFilteredBrownianReal_cond hβt hE0 hQE
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hW : WinHyp 𝓗 (Q[|E]) q μ ρ p cap (a0F p w g) w g β βt ((m : ℝ) + 1) E :=
    { hq := hq.1, hε := hε, hε4 := hε4, hm := hm, hwm := hwm, hwc := hwc, hgm := hgm, hgc := hgc,
      ha := measurable_a0F hwm hgm, hB := hBc, hBc := hβtc
      hB0 := fun ω => by
        have := hgir ω 0 zero_le
        rw [this, hβ0]; simp
      hG := hE0
      good := fun ω hω =>
        { path := hpath ω hω.1
          gir := fun t ht => hgir ω t ht
          y0mem := by
            have := hω.2.1
            exact ⟨by linarith [this.1, hε], by linarith [this.2, hε]⟩
          a0mem := hω.2.2.1 } }
  have hPG : ∀ᵐ ω ∂Q[|E], ω ∈ E := ae_cond_mem hEm
  have hy4 : ∀ ω ∈ E, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) := fun ω hω => hω.2.1
  have hgap' : ∀ ω ∈ E, GapOn (rp w ω) (rp g ω) (S2 p w E cap ω) := fun ω hω =>
    hgap ω hω.1 _ (NNReal.coe_nonneg _)
  have hx : ∀ ω ∈ E, Vh (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xv := fun ω hω => by
    rw [Vh_zero_eq hwc hε hεπ]; exact hω.2.2.2.2
  cases side
  · have hneg : ∀ ω ∈ E, Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) < 0 := fun ω hω => by
      rw [bb_zero hwc hε hεπ]; simpa using hω.2.2.2.1
    simp only [Bool.false_eq_true, if_false] at hxv
    exact hW.ae_canon_polar_left hq hρ hPG hcap hy4 hgap' hneg hxv hx hY
  · have hpos : ∀ ω ∈ E, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) := fun ω hω => by
      rw [bb_zero hwc hε hεπ]; simpa using hω.2.2.2.1
    simp only [if_true] at hxv
    exact hW.ae_canon_polar_right hq hρ hPG hcap hy4 hgap' hpos hxv hx hY

/-- **Canonical window traces**, almost surely, on the good event, for a pole with clearance
`4ε` at time 0 that is not the force point. -/
theorem ae_canonW_polarity (hq : flowing q) (hε : 0 < p.ε) (hε4 : 4 * p.ε ≤ π) (hρ : -2 < ρ)
    (hcap : 0 < cap) (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω)) (hβ0 : ∀ ω, β 0 ω = 0)
    (hGd : MeasurableSet[𝓗 0] Gd)
    (hpath : ∀ ω ∈ Gd, GoodPath q μ ρ (rp w ω) (rp g ω) (rp β ω))
    (hgap : ∀ ω ∈ Gd, ∀ T : ℝ, 0 ≤ T → GapOn (rp w ω) (rp g ω) T)
    {Y : Ω → ℝ} (hY : Measurable[𝓗 0] Y) :
    ∀ᵐ ω ∂P, ω ∈ Gd → y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) →
      Real.sin ((y0 p w ω - g 0 ω) / 2) ≠ 0 → CanonWPolarity p cap (a0F p w g) w Y ω := by
  have hεπ : p.ε < π := by linarith
  have hev := fun (side : Bool) (xv : ℝ) (hxv : if side then 0 ≤ xv else xv ≤ 0) =>
    ae_all_iff.2 fun m : ℕ => ae_canonW_polarity_event (μ := μ) (cap := cap) hq hε hε4 hρ hcap hwm hwc
      hgm hgc hβ hβc hβ0 hGd hpath hgap hY m side xv hxv
  filter_upwards [hev true 1 (by simp), hev true 0 (by simp), hev (!true) (-1) (by simp),
    hev (!true) 0 (by simp)] with ω hR1 hR0 hL1 hL0 hω hy hb
  have hg : g 0 ω ∈ Icc 0 (2 * π) := by
    have := (hgap ω hω 0 le_rfl).range 0
    rwa [rp_zero] at this
  have hy' : y0 p w ω ∈ Icc p.ε (2 * π - p.ε) :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hv := vOf_eq hε hy' hg hb
  have hyI : y0 p w ω ∈ Ioo 0 (2 * π) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨m, hm⟩ := exists_nat_mem_Icc (aOf_pos (g := g 0 ω) hyI)
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · by_cases hgi : g 0 ω ∈ Ioo 0 (2 * π)
    · rw [if_pos hgi, if_neg (not_lt.2 hneg.le)] at hv
      exact hL1 m ⟨hω, hy, hm, by simpa using hneg, hv⟩
    · rw [if_neg hgi] at hv
      exact hL0 m ⟨hω, hy, hm, by simpa using hneg, hv⟩
  · by_cases hgi : g 0 ω ∈ Ioo 0 (2 * π)
    · rw [if_pos hgi, if_pos hpos] at hv
      exact hR1 m ⟨hω, hy, hm, by simpa using hpos, hv⟩
    · rw [if_neg hgi] at hv
      exact hR0 m ⟨hω, hy, hm, by simpa using hpos, hv⟩


end Win

end IGBlueprint.Lib.ChartInst
