import IGBlueprint.Lib.N8_2Match
import IGBlueprint.Lib.N8_2Factor

/-! # 8.2: the up-side match of coded records, split into chart and wall parts

The coded downward kernel (`N8_2Factor`, `N8_2FoldRead`) is read at the record code
`codeOf code ω r = (code r, ω (side, wall))`, and the body checks ask for `UpMatchTV` along
`codeClose (codeOf code ω)` (row 15, up side). Through a measurable lift `Ψ` of original records
(`N8_2Match.upMatchTV_of_lift`), this splits into two independent closeness statements under the
original record law: the chart codes of `Ψ l` and `l` are close (convergence of the incident pocket
charts when the boundary changes far away), and the wall codes are close (the wall-code topology
along `changeTop`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2CodeSplit

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_2Down IGBlueprint.Lib.N8_2Split
  IGBlueprint.Lib.N8_2Factor

section Code

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-- Records whose coded pair is not `ρ`-close have a `ρ`-far chart code or a `ρ`-far wall code. -/
theorem not_codeClose_subset {Z : Type} [MetricSpace Z] {code : UpData → C(N42_1ChartRead.K, Sph)}
    {ω : Side × Wall → Z} (Ψ : UpData → UpData) (ρ : ℝ) :
    {l : UpData | (Ψ l, l) ∉ N8_2DownCont.codeClose (codeOf code ω) ρ} ⊆
      {l | ρ ≤ dist (code (Ψ l)) (code l)} ∪
        {l | ρ ≤ dist (ω ((Ψ l).2.2.1, (Ψ l).2.2.2)) (ω (l.2.2.1, l.2.2.2))} := by
  intro l hl
  have h : ρ ≤ dist (codeOf code ω (Ψ l)) (codeOf code ω l) := not_lt.1 hl
  rw [Prod.dist_eq] at h
  rcases le_max_iff.1 h with h1 | h2
  · exact Or.inl h1
  · exact Or.inr h2

/-- **UpMatchTV along the coded records from a lift with close chart and wall codes.** -/
theorem upMatchTV_codeClose_of_lift (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k) {Z : Type}
    [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    {code : UpData → C(N42_1ChartRead.K, Sph)} {ω : Side × Wall → Z}
    (hcode : Measurable code) (hω : Measurable ω)
    (hlift : ∀ (w : Wall) (c : ℕ → ℝ), w.valid → w.top < 0 →
      (∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) → Tendsto c atTop atTop →
      ∀ ρ : ℝ, 0 < ρ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∃ Ψ : UpData → UpData, Measurable Ψ ∧
          N8_2TV.TVLe (upLaw k (w.changeTop (c n))) ((upLaw k w).map Ψ) (ENNReal.ofReal ε) ∧
          upLaw k w {l | ρ ≤ dist (code (Ψ l)) (code l)} ≤ ENNReal.ofReal (ε / 2) ∧
          upLaw k w {l | ρ ≤ dist (ω ((Ψ l).2.2.1, (Ψ l).2.2.2)) (ω (l.2.2.1, l.2.2.2))} ≤
            ENNReal.ofReal (ε / 2)) :
    N8_2Match.UpMatchTV k (N8_2DownCont.codeClose (codeOf code ω)) := by
  refine N8_2Match.upMatchTV_of_lift h73 hk
    (fun ρ => N8_2DownCont.measurableSet_codeClose (measurable_codeOf hcode hω) ρ) ?_
  intro w c hw ht hc hcl ρ hρ ε hε
  filter_upwards [hlift w c hw ht hc hcl ρ hρ ε hε] with n hn
  obtain ⟨Ψ, hΨ, htv, h1, h2⟩ := hn
  refine ⟨Ψ, hΨ, htv, ?_⟩
  have hhalf : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    have h2' : 0 ≤ ε / 2 := by linarith
    rw [← ENNReal.ofReal_add h2' h2']
    congr 1
    ring
  calc upLaw k w {l | (Ψ l, l) ∉ N8_2DownCont.codeClose (codeOf code ω) ρ}
      ≤ upLaw k w ({l | ρ ≤ dist (code (Ψ l)) (code l)} ∪
          {l | ρ ≤ dist (ω ((Ψ l).2.2.1, (Ψ l).2.2.2)) (ω (l.2.2.1, l.2.2.2))}) :=
        measure_mono (not_codeClose_subset Ψ ρ)
    _ ≤ upLaw k w {l | ρ ≤ dist (code (Ψ l)) (code l)} +
          upLaw k w {l | ρ ≤ dist (ω ((Ψ l).2.2.1, (Ψ l).2.2.2)) (ω (l.2.2.1, l.2.2.2))} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal ε := hhalf

/-- Pointwise form: a pair outside `codeClose` has a far chart code or a far wall code. -/
theorem not_codeClose_or {Z : Type} [MetricSpace Z] {code : UpData → C(N42_1ChartRead.K, Sph)}
    {ω : Side × Wall → Z} {ρ : ℝ} {p : UpData × UpData}
    (hp : p ∉ N8_2DownCont.codeClose (codeOf code ω) ρ) :
    ρ ≤ dist (code p.1) (code p.2) ∨
      ρ ≤ dist (ω (p.1.2.2.1, p.1.2.2.2)) (ω (p.2.2.2.1, p.2.2.2.2)) := by
  have h : ρ ≤ dist (codeOf code ω p.1) (codeOf code ω p.2) := not_lt.1 hp
  rw [Prod.dist_eq] at h
  exact le_max_iff.1 h

/-- The chart tail of a kernel lift is measurable in the original record. -/
theorem measurable_chartTail (Ψ : ProbabilityTheory.Kernel UpData UpData)
    [ProbabilityTheory.IsSFiniteKernel Ψ] {code : UpData → C(N42_1ChartRead.K, Sph)}
    (hcode : Measurable code) (ρ : ℝ) :
    Measurable fun l : UpData => Ψ l {l' | ρ ≤ dist (code l') (code l)} := by
  have hS : MeasurableSet {p : UpData × UpData | ρ ≤ dist (code p.2) (code p.1)} :=
    measurableSet_le measurable_const
      ((hcode.comp measurable_snd).dist (hcode.comp measurable_fst))
  have h := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := Ψ) hS
  simpa only [Set.preimage_ofPred_eq] using h

/-- Sectionwise form of `not_codeClose_subset`. -/
theorem codeTail_subset {Z : Type} [MetricSpace Z] (code : UpData → C(N42_1ChartRead.K, Sph))
    (ω : Side × Wall → Z) (ρ : ℝ) (l : UpData) :
    {l' : UpData | (l', l) ∉ N8_2DownCont.codeClose (codeOf code ω) ρ} ⊆
      {l' | ρ ≤ dist (code l') (code l)} ∪
        {l' | ρ ≤ dist (ω (l'.2.2.1, l'.2.2.2)) (ω (l.2.2.1, l.2.2.2))} := by
  intro l' hl'
  rcases not_codeClose_or (code := code) (ω := ω) (ρ := ρ) (p := (l', l)) hl' with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- **UpMatchTV along the coded records from a kernel lift with close chart and wall codes.**
The changed pass follows the far lift of the original records and then resumes with fresh noise,
so the lift is a Markov kernel (`N8_2Match.upMatchTV_of_kernelLift`); the two tails are integrated
against the original record law. -/
theorem upMatchTV_codeClose_of_kernelLift (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k)
    {Z : Type} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    {code : UpData → C(N42_1ChartRead.K, Sph)} {ω : Side × Wall → Z}
    (hcode : Measurable code) (hω : Measurable ω)
    (hlift : ∀ (w : Wall) (c : ℕ → ℝ), w.valid → w.top < 0 →
      (∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) → Tendsto c atTop atTop →
      ∀ ρ : ℝ, 0 < ρ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∃ Ψ : ProbabilityTheory.Kernel UpData UpData, ProbabilityTheory.IsMarkovKernel Ψ ∧
          N8_2TV.TVLe (upLaw k (w.changeTop (c n))) ((upLaw k w).bind Ψ) (ENNReal.ofReal ε) ∧
          ∫⁻ l, Ψ l {l' | ρ ≤ dist (code l') (code l)} ∂(upLaw k w) ≤ ENNReal.ofReal (ε / 2) ∧
          ∫⁻ l, Ψ l {l' | ρ ≤ dist (ω (l'.2.2.1, l'.2.2.2)) (ω (l.2.2.1, l.2.2.2))}
            ∂(upLaw k w) ≤ ENNReal.ofReal (ε / 2)) :
    N8_2Match.UpMatchTV k (N8_2DownCont.codeClose (codeOf code ω)) := by
  refine N8_2Match.upMatchTV_of_kernelLift h73 hk
    (fun ρ => N8_2DownCont.measurableSet_codeClose (measurable_codeOf hcode hω) ρ) ?_
  intro w c hw ht hc hcl ρ hρ ε hε
  filter_upwards [hlift w c hw ht hc hcl ρ hρ ε hε] with n hn
  obtain ⟨Ψ, hΨ, htv, h1, h2⟩ := hn
  haveI := hΨ
  refine ⟨Ψ, hΨ, htv, ?_⟩
  have hhalf : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    have h2' : 0 ≤ ε / 2 := by linarith
    rw [← ENNReal.ofReal_add h2' h2']
    congr 1
    ring
  have hf : Measurable fun l : UpData => Ψ l {l' | ρ ≤ dist (code l') (code l)} :=
    measurable_chartTail Ψ hcode ρ
  have hsub := codeTail_subset code ω ρ
  calc ∫⁻ l, Ψ l {l' | (l', l) ∉ N8_2DownCont.codeClose (codeOf code ω) ρ} ∂(upLaw k w)
      ≤ ∫⁻ l, (Ψ l {l' | ρ ≤ dist (code l') (code l)} +
          Ψ l {l' | ρ ≤ dist (ω (l'.2.2.1, l'.2.2.2)) (ω (l.2.2.1, l.2.2.2))}) ∂(upLaw k w) :=
        lintegral_mono fun l => (measure_mono (hsub l)).trans (measure_union_le _ _)
    _ = ∫⁻ l, Ψ l {l' | ρ ≤ dist (code l') (code l)} ∂(upLaw k w) +
          ∫⁻ l, Ψ l {l' | ρ ≤ dist (ω (l'.2.2.1, l'.2.2.2)) (ω (l.2.2.1, l.2.2.2))}
            ∂(upLaw k w) :=
        lintegral_add_left hf _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal ε := hhalf

end Code

end IGBlueprint.Lib.N8_2CodeSplit
