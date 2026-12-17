import IGBlueprint.Lib.RadialChordalEvol
import IGBlueprint.Lib.ChartFinB

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # Girsanov for the chart of a circle word

Assume, under `P`:
- a continuous adapted driver `w` solving the driver equation of a word along a Brownian motion
  `β` on a time-0 event `G`;
- the proxy gap of the force sum `Fp`, which is progressive.

Then there is an equivalent probability `Q` under which `WinHypG` holds (`exists_winHypG`). The
pole drift `thG` is continuous and bounded (the pole is clamped), and `ChartGirs.exists_girsanov`
removes it. Under `Q`, `WinHypG.isSLEEvolutionUpTo` then makes the chart of the word an
`SLE_q(ρ)` evolution. Almost sure statements under `Q` hold under `P`
(`ae_of_equiv`). -/

namespace IGBlueprint.Lib.RadialChordalLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto
  IGBlueprint.Lib.ChartGen IGBlueprint.Lib.ChartInst

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The window hypotheses of a word under an equivalent probability.** -/
theorem exists_winHypG {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {q μ ρ' : ℝ} {p : Prm} {cap : ℝ≥0} {a0 : Ω → ℝ} {w Fp β : ℝ≥0 → Ω → ℝ} {m : ℝ}
    {G : Set Ω} (hq : 0 < q) (hε : 0 < p.ε) (hε4 : 4 * p.ε ≤ π) (hm : 0 < m)
    (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hFp : IsStronglyProgressive 𝓗 Fp) (ha : Measurable[𝓗 0] a0)
    (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω)) (hβ0 : ∀ ω, β 0 ω = 0)
    (hG : MeasurableSet[𝓗 0] G)
    (hpath : ∀ ω ∈ G, GoodPath q μ ρ' (rp w ω) (gArt ρ' (rp Fp ω)) (rp β ω))
    (hy : ∀ ω ∈ G, ChartProc.y0 p w ω ∈ Icc (2 * p.ε) (2 * π - 2 * p.ε))
    (ha0 : ∀ ω ∈ G, a0 ω ∈ Icc (1 / m) m) :
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧ ∃ βt : ℝ≥0 → Ω → ℝ,
      WinHypG 𝓗 Q q μ ρ' p cap a0 w (gArtP ρ' Fp) β βt m G := by
  have hεπ : p.ε < π := by linarith [Real.pi_pos]
  obtain ⟨Q, hQ, βt, hβt, hβtc, hgir⟩ := ChartGirs.exists_girsanov hβ hβc
    (Y := Yt p w) (measurable_Yt hwm hwc hε hεπ) (continuous_Yt hwc hε hεπ)
    (continuous_thG (q := q) (μ := μ) (ρ := ρ') hε hεπ) (abs_thG_le hq hε hεπ) cap
  refine ⟨Q, hQ, βt, ?_⟩
  exact
    { hq := hq, hε := hε, hε4 := hε4, hm := hm, hwm := hwm, hwc := hwc,
      hgp := prog_gArtP hFp ρ', ha := ha, hB := hβt, hBc := hβtc
      hB0 := fun ω => by
        have := hgir ω 0 zero_le
        rw [this, hβ0]; simp
      hG := hG
      good := fun ω hω =>
        { path := by rw [rp_gArtP]; exact hpath ω hω
          gir := fun t ht => hgir ω t ht
          y0mem := hy ω hω
          a0mem := ha0 ω hω } }

/-- Almost sure statements transfer between equivalent probabilities. -/
theorem ae_of_equiv {P Q : Measure Ω} (hQ : MathFin.IsEquivProbMeasure P Q) {C : Ω → Prop}
    (h : ∀ᵐ ω ∂Q, C ω) : ∀ᵐ ω ∂P, C ω :=
  hQ.ac'.ae_le h

end IGBlueprint.Lib.RadialChordalLaw
