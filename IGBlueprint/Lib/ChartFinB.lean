import IGBlueprint.Lib.ChartFinA
import IGBlueprint.Lib.ChartGirs
import InteractingSLE.Spec.AuditFix.MarkovZero

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # Canonical window traces under the original measure

For a driver `w` and gap `g` adapted to `𝓗` and solving the radial gap system along a Brownian
motion `β` (on a time-0 event `Gd`), Girsanov's theorem (`ChartGirs.exists_girsanov`) removes the
drift of the pole, conditioning on time-0 events fixes the word, and the window theorem
(`WinHyp.ae_canon_right/left`) gives, almost surely, the canonical window trace of every window
`T₀ < cap` along which the pole keeps clearance `4ε`. -/

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The canonical window traces of one path, for windows shorter than `cap`. -/
def CanonW (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
    (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
    ∃ η' : ℝ → ℂ,
      IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
        (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
      ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0))

/-- From the conditional measure to the measure, on the conditioning event. -/
theorem ae_of_cond {Q : Measure Ω} [IsFiniteMeasure Q] {E : Set Ω} (hE : MeasurableSet E)
    {C : Ω → Prop} (h : ∀ᵐ ω ∂Q[|E], ω ∈ E → C ω) : ∀ᵐ ω ∂Q, ω ∈ E → C ω := by
  rw [ae_iff] at h ⊢
  rw [cond_apply hE] at h
  have hinv : (Q E)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top Q E)
  have h2 := (mul_eq_zero.1 h).resolve_left hinv
  have e : E ∩ {ω | ¬(ω ∈ E → C ω)} = {ω | ¬(ω ∈ E → C ω)} :=
    inter_eq_right.2 fun ω hω => by
      by_contra hn; exact hω fun h' => absurd h' hn
  rwa [e] at h2

theorem exists_nat_mem_Icc {a : ℝ} (ha : 0 < a) :
    ∃ m : ℕ, a ∈ Icc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (max a (1 / a))
  refine ⟨m, ?_, ?_⟩
  · have h1 : 1 / a ≤ (m : ℝ) + 1 := by linarith [le_max_right a (1 / a)]
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ ha] at h1
    linarith
  · linarith [le_max_left a (1 / a)]

/-- The pole drift is continuous and bounded. -/
theorem continuous_thG {q μ ρ ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    Continuous (thG q μ ρ ε) :=
  ((continuous_const.mul (continuous_gDrift_one hε hεπ)).add continuous_const).div_const _

theorem abs_thG_le {q μ ρ ε : ℝ} (hq : 0 < q) (hε : 0 < ε) (hεπ : ε < π) (y : ℝ) :
    |thG q μ ρ ε y| ≤ (|(q - 6 - ρ) / 2| * Real.cot (ε / 2) + |q * μ|) / Real.sqrt q := by
  have h1 := abs_gDrift_le (a := 1) (m := 0) zero_le_one hε hεπ y
  simp only [one_mul, abs_zero, add_zero] at h1
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  rw [thG, abs_div, abs_of_pos hs]
  gcongr
  calc |(q - 6 - ρ) / 2 * gDrift 1 0 ε y + q * μ|
      ≤ |(q - 6 - ρ) / 2 * gDrift 1 0 ε y| + |q * μ| := abs_add_le _ _
    _ = |(q - 6 - ρ) / 2| * |gDrift 1 0 ε y| + |q * μ| := by rw [abs_mul]
    _ ≤ |(q - 6 - ρ) / 2| * Real.cot (ε / 2) + |q * μ| := by gcongr

section Win

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {w g β : ℝ≥0 → Ω → ℝ} {Gd : Set Ω}

/-- The time-0 event of a word: good, pole range, scale range, side, force point value. -/
def EvW (p : Prm) (w g : ℝ≥0 → Ω → ℝ) (Gd : Set Ω) (m : ℕ) (side : Bool) (xv : ℝ) : Set Ω :=
  {ω | ω ∈ Gd ∧ y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) ∧
    a0F p w g ω ∈ Icc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1) ∧
    (if side then 0 < Real.sin ((y0 p w ω - g 0 ω) / 2)
      else Real.sin ((y0 p w ω - g 0 ω) / 2) < 0) ∧
    vOf p.ε (y0 p w ω) (g 0 ω) = xv}

theorem measurableSet_EvW (hε : 0 < p.ε) (hεπ : p.ε < π) (hwm : StronglyAdapted 𝓗 w)
    (hgm : StronglyAdapted 𝓗 g) (hGd : MeasurableSet[𝓗 0] Gd) (m : ℕ) (side : Bool) (xv : ℝ) :
    MeasurableSet[𝓗 0] (EvW p w g Gd m side xv) := by
  have hy := measurable_y0' (p := p) hwm
  have hg : Measurable[𝓗 0] (g 0) := (hgm 0).measurable
  have hs : Measurable[𝓗 0] fun ω => Real.sin ((y0 p w ω - g 0 ω) / 2) :=
    Real.continuous_sin.measurable.comp ((hy.sub hg).div_const 2)
  have hv : Measurable[𝓗 0] fun ω => vOf p.ε (y0 p w ω) (g 0 ω) :=
    (measurable_vOf hε hεπ).comp (hy.prodMk hg)
  refine hGd.inter ((hy measurableSet_Icc).inter (((measurable_a0F hwm hgm) measurableSet_Icc).inter
    (MeasurableSet.inter ?_ (hv (measurableSet_singleton xv)))))
  cases side
  · exact measurableSet_lt hs measurable_const
  · exact measurableSet_lt measurable_const hs

variable [IsProbabilityMeasure P]

/-- **One word event.** -/
theorem ae_canonW_event (hq : 0 < q) (hε : 0 < p.ε) (hε4 : 4 * p.ε ≤ π) (hρ : -2 < ρ)
    (hcap : 0 < cap) (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω)) (hβ0 : ∀ ω, β 0 ω = 0)
    (hGd : MeasurableSet[𝓗 0] Gd)
    (hpath : ∀ ω ∈ Gd, GoodPath q μ ρ (rp w ω) (rp g ω) (rp β ω))
    (hgap : ∀ ω ∈ Gd, ∀ T : ℝ, 0 ≤ T → GapOn (rp w ω) (rp g ω) T)
    (m : ℕ) (side : Bool) (xv : ℝ) (hxv : if side then 0 ≤ xv else xv ≤ 0) :
    ∀ᵐ ω ∂P, ω ∈ EvW p w g Gd m side xv → CanonW p cap (a0F p w g) w ω := by
  have hεπ : p.ε < π := by linarith
  set E := EvW p w g Gd m side xv with hEdef
  have hE0 : MeasurableSet[𝓗 0] E := measurableSet_EvW hε hεπ hwm hgm hGd m side xv
  have hEm : MeasurableSet E := 𝓗.le 0 _ hE0
  obtain ⟨Q, hQ, βt, hβt, hβtc, hgir⟩ := ChartGirs.exists_girsanov hβ hβc
    (Y := Yt p w) (measurable_Yt hwm hwc hε hεπ) (continuous_Yt hwc hε hεπ)
    (continuous_thG (q := q) (μ := μ) (ρ := ρ) hε hεπ) (abs_thG_le hq hε hεπ) cap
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
    { hq := hq, hε := hε, hε4 := hε4, hm := hm, hwm := hwm, hwc := hwc, hgm := hgm, hgc := hgc,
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
    exact hW.ae_canon_left hρ hPG hcap hy4 hgap' hneg hxv hx
  · have hpos : ∀ ω ∈ E, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) := fun ω hω => by
      rw [bb_zero hwc hε hεπ]; simpa using hω.2.2.2.1
    simp only [if_true] at hxv
    exact hW.ae_canon_right hρ hPG hcap hy4 hgap' hpos hxv hx

/-- **Canonical window traces**, almost surely, on the good event, for a pole with clearance
`4ε` at time 0 that is not the force point. -/
theorem ae_canonW (hq : 0 < q) (hε : 0 < p.ε) (hε4 : 4 * p.ε ≤ π) (hρ : -2 < ρ)
    (hcap : 0 < cap) (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω)) (hβ0 : ∀ ω, β 0 ω = 0)
    (hGd : MeasurableSet[𝓗 0] Gd)
    (hpath : ∀ ω ∈ Gd, GoodPath q μ ρ (rp w ω) (rp g ω) (rp β ω))
    (hgap : ∀ ω ∈ Gd, ∀ T : ℝ, 0 ≤ T → GapOn (rp w ω) (rp g ω) T) :
    ∀ᵐ ω ∂P, ω ∈ Gd → y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) →
      Real.sin ((y0 p w ω - g 0 ω) / 2) ≠ 0 → CanonW p cap (a0F p w g) w ω := by
  have hεπ : p.ε < π := by linarith
  have hev := fun (side : Bool) (xv : ℝ) (hxv : if side then 0 ≤ xv else xv ≤ 0) =>
    ae_all_iff.2 fun m : ℕ => ae_canonW_event (μ := μ) (cap := cap) hq hε hε4 hρ hcap hwm hwc
      hgm hgc hβ hβc hβ0 hGd hpath hgap m side xv hxv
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
