import IGBlueprint.Lib.N8_2CodeSplit

/-! # Node 8.2, row 15 (up side): chart and wall tails of a lift from a.e. convergence

`N8_2CodeSplit.upMatchTV_codeClose_of_lift` asks, for each far change and each `ρ, ε > 0`,
for eventually a measurable lift `Ψ` of original records with:
* a TV part;
* a chart tail `upLaw k w {l | ρ ≤ dist (code (Ψ l)) (code l)} ≤ ε / 2`;
* a wall tail, the same bound for the wall code `ω`.

When the lifts form one sequence `L n` and the lifted codes converge to the original codes almost
surely, both tails are eventually small, because a.e. convergence implies convergence in measure
on a finite measure (Mathlib `tendstoInMeasure_of_tendsto_ae`). The chart convergence is row 15
(C3) for one record, `N8_2C3.tendsto_code_far`. The wall convergence is the continuity of the
wall code along the far change.

* `tail_tendsto_of_ae`: tails of an a.e. convergent sequence vanish.
* `eventually_tail_le`: they are eventually below any positive bound.
* `upMatchTV_codeClose_of_seqLift`: the `UpMatchTV` conclusion of the function-lift form from
  one sequence of measurable lifts, with TV distance eventually below every `ε > 0` and a.e.
  convergence of the chart and wall codes.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2TailAE

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_2Down IGBlueprint.Lib.N8_2Split
  IGBlueprint.Lib.N8_2Factor

/-- **Tails vanish under a.e. convergence** on a finite measure. -/
theorem tail_tendsto_of_ae {α Z : Type*} [MeasurableSpace α] [PseudoMetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → α → Z} {g : α → Z} (hf : ∀ n, Measurable (f n))
    (hfg : ∀ᵐ l ∂μ, Tendsto (fun n => f n l) atTop (𝓝 (g l))) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n => μ {l | ρ ≤ dist (f n l) (g l)}) atTop (𝓝 0) :=
  tendstoInMeasure_iff_dist.1
    (tendstoInMeasure_of_tendsto_ae (fun n => (hf n).aestronglyMeasurable) hfg) ρ hρ

/-- **Eventually small tails** under a.e. convergence on a finite measure. -/
theorem eventually_tail_le {α Z : Type*} [MeasurableSpace α] [PseudoMetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → α → Z} {g : α → Z} (hf : ∀ n, Measurable (f n))
    (hfg : ∀ᵐ l ∂μ, Tendsto (fun n => f n l) atTop (𝓝 (g l))) {ρ : ℝ} (hρ : 0 < ρ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, μ {l | ρ ≤ dist (f n l) (g l)} ≤ ENNReal.ofReal ε :=
  ENNReal.tendsto_nhds_zero.1 (tail_tendsto_of_ae hf hfg hρ) _ (ENNReal.ofReal_pos.2 hε)

section Code

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-- **Row 15, up side, from one sequence of lifts.** Suppose that for each far change there is
one sequence of measurable lifts `L n` with TV distance eventually below every `ε > 0`, and that
the chart and wall codes of the lifted records converge to those of the original records almost
surely. Then `UpMatchTV` holds along `codeClose (codeOf code ω)`. -/
theorem upMatchTV_codeClose_of_seqLift (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k)
    {Z : Type} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    {code : UpData → C(N42_1ChartRead.K, Sph)} {ω : Side × Wall → Z}
    (hcode : Measurable code) (hω : Measurable ω)
    (hlift : ∀ (w : Wall) (c : ℕ → ℝ), w.valid → w.top < 0 →
      (∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) → Tendsto c atTop atTop →
      ∃ L : ℕ → UpData → UpData, (∀ n, Measurable (L n)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
          N8_2TV.TVLe (upLaw k (w.changeTop (c n))) ((upLaw k w).map (L n))
            (ENNReal.ofReal ε)) ∧
        (∀ᵐ l ∂(upLaw k w), Tendsto (fun n => code (L n l)) atTop (𝓝 (code l))) ∧
        (∀ᵐ l ∂(upLaw k w), Tendsto (fun n => ω ((L n l).2.2.1, (L n l).2.2.2)) atTop
          (𝓝 (ω (l.2.2.1, l.2.2.2))))) :
    N8_2Match.UpMatchTV k (N8_2DownCont.codeClose (codeOf code ω)) := by
  refine N8_2CodeSplit.upMatchTV_codeClose_of_lift h73 hk hcode hω ?_
  intro w c hw ht hc hcl ρ hρ ε hε
  obtain ⟨L, hL, htv, hcv, hωv⟩ := hlift w c hw ht hc hcl
  have : IsProbabilityMeasure ((passWord k .left w).field k) := (h73 k .left w hk hw).2.1
  have : IsProbabilityMeasure (upLaw k w) := by
    unfold upLaw
    infer_instance
  have hε2 : 0 < ε / 2 := by linarith
  have h2 : Measurable fun r : UpData => r.2.2 := measurable_snd.comp measurable_snd
  have hwm : Measurable fun r : UpData => (r.2.2.1, r.2.2.2) := h2.fst.prodMk h2.snd
  filter_upwards [htv ε hε,
    eventually_tail_le (f := fun n l => code (L n l)) (g := code)
      (fun n => hcode.comp (hL n)) hcv hρ hε2,
    eventually_tail_le (f := fun n l => ω ((L n l).2.2.1, (L n l).2.2.2))
      (g := fun l => ω (l.2.2.1, l.2.2.2))
      (fun n => hω.comp (hwm.comp (hL n))) hωv hρ hε2] with n h1 h2 h3
  exact ⟨L n, hL n, h1, h2, h3⟩

end Code

end IGBlueprint.Lib.N8_2TailAE
