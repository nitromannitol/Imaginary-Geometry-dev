import IGBlueprint.Lib.N8_2Split
import IGBlueprint.Lib.N8_2Prox
import IGBlueprint.Lib.N8_2DownArc
import IGBlueprint.Lib.N42_1RecordOperations

/-!
# Node 8.2, rows 15-18: the downward comparison from weak continuity (C1 board draft)

`DownMatch` asks only for `Near` closeness of the downward kernels at matched records, a
Lévy–Prokhorov-type bound, not total variation. So it follows from weak continuity of the kernel
in a coding of the upward end data, by compactness:

* `near_of_levyProkhorovEDist_lt'`: a Lévy–Prokhorov distance below `ε` gives `Near ε ε`.
* `exists_uniform_near_kernel`: a kernel weakly continuous at every point of a compact `B` is
  uniformly `Near` around `B` (Heine–Cantor at a compact set).
* `exists_compact_of_ae`: a full-mass measurable set holds a compact set of almost full mass
  (inner regularity on a complete second-countable space).
* `near_chart_change`: uniformly `r`-close charts (on a compact set holding the traces) read a
  law `Near ρ 0` for `ρ > r`: the chart variable of the downward kernel, deterministically.
* `near_code_change`: the same for the chart codes `C(closure half, Sph)` read by
  `N42_1RecordOperations.mapCurve`, which is the code form of the downward kernel's chart variable.
* `codeClose e ρ`: the matched family of records whose codes are `ρ`-close.
* `downMatch_of_ae_cont`: if the downward kernel is `K ∘ e`, and `K` is weakly continuous on a
  measurable set that holds almost every coded record, then `DownMatch` holds along `codeClose e`.

This replaces the total-variation and truncation form (`N8_2DownArc.DownArc`) of rows 15-18 by
one continuity premise: the downward law depends weakly continuously on the coded upward end
data, almost everywhere. It is the kind of statement N1's 8.4 drafts prove for the downward
shield kernel (`N8_4Down.downShieldKer_weakFor_of_upArcLaw`: uniform chart convergence and weak
convergence of the upward arc laws of the flipped walls).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2DownCont

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_2Down IGBlueprint.Lib.N8_2Split
  IGBlueprint.Lib.N8_2Prox

section Generic

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **A small Lévy–Prokhorov distance gives `Near`** (from the second law to the first). -/
theorem near_of_levyProkhorovEDist_lt' {μ ν : Measure X} {ε : ℝ} (hε : 0 ≤ ε)
    (h : levyProkhorovEDist μ ν < ENNReal.ofReal ε) : Near ε (ENNReal.ofReal ε) ν μ := by
  intro B hB
  have hle := right_measure_le_of_levyProkhorovEDist_lt h hB
  rwa [ENNReal.toReal_ofReal hε] at hle

/-- A probability kernel as a map into probability measures (weak topology). -/
def toPM {Y : Type} (K : Y → Measure X) (hK : ∀ y, IsProbabilityMeasure (K y)) :
    Y → ProbabilityMeasure X :=
  fun y => ⟨K y, hK y⟩

variable [TopologicalSpace.SeparableSpace X]

/-- **Uniform nearness around a compact set.** A probability kernel that is weakly continuous at
every point of a compact `B` makes every point within `ρ` of `B` `ε`-near to it. -/
theorem exists_uniform_near_kernel {Y : Type} [PseudoMetricSpace Y] {K : Y → Measure X}
    (hK : ∀ y, IsProbabilityMeasure (K y)) {B : Set Y} (hB : IsCompact B)
    (hc : ∀ y ∈ B, ContinuousAt (toPM K hK) y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ y ∈ B, ∀ y' : Y, dist y y' < ρ → Near ε (ENNReal.ofReal ε) (K y') (K y) := by
  set L : Y → LevyProkhorov (ProbabilityMeasure X) := fun y =>
    LevyProkhorov.ofMeasure (α := ProbabilityMeasure X) (toPM K hK y) with hLdef
  have hLc : ∀ y ∈ B, ContinuousAt L y := fun y hy =>
    ContinuousAt.comp (f := toPM K hK)
      (LevyProkhorov.continuous_ofMeasure_probabilityMeasure (Ω := X)).continuousAt (hc y hy)
  have hU := hB.uniformContinuousAt_of_continuousAt L hLc (Metric.dist_mem_uniformity hε)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_uniformity_dist.1 hU
  refine ⟨ρ, hρ, fun y hy y' hyy' => ?_⟩
  have h1 : dist (L y) (L y') < ε := hρU hyy' hy
  haveI := hK y
  haveI := hK y'
  have h1' : (levyProkhorovEDist (K y) (K y')).toReal < ε := by
    rw [LevyProkhorov.dist_probabilityMeasure_def] at h1
    exact h1
  have h2 : levyProkhorovEDist (K y) (K y') < ENNReal.ofReal ε :=
    (ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top _ _)).2 h1'
  exact near_of_levyProkhorovEDist_lt' hε.le h2

end Generic

/-- **A compact set of almost full mass inside a full-mass set** (inner regularity). -/
theorem exists_compact_of_ae {Y : Type} [MetricSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y)
    [IsFiniteMeasure ν] {C : Set Y} (hC : MeasurableSet C) (hν : ∀ᵐ y ∂ν, y ∈ C) {ε : ℝ}
    (hε : 0 < ε) : ∃ B ⊆ C, IsCompact B ∧ ν Bᶜ ≤ ENNReal.ofReal ε := by
  obtain ⟨B, hBC, hB, hlt⟩ :=
    hC.exists_isCompact_lt_add (measure_ne_top ν C) (ENNReal.ofReal_pos.2 hε).ne'
  refine ⟨B, hBC, hB, ?_⟩
  have hBm : MeasurableSet B := hB.isClosed.measurableSet
  have hCc : ν Cᶜ = 0 := ae_iff.1 hν
  have h1 : ν Bᶜ ≤ ν Cᶜ + ν (C \ B) := by
    refine (measure_mono fun y hy => ?_).trans (measure_union_le Cᶜ (C \ B))
    by_cases h : y ∈ C
    · exact Set.mem_union_right _ ((Set.mem_diff y).2 ⟨h, hy⟩)
    · exact Set.mem_union_left _ (show y ∈ Cᶜ from h)
  have h2 : ν (C \ B) = ν C - ν B := measure_diff hBC hBm.nullMeasurableSet (measure_ne_top ν B)
  rw [hCc, zero_add, h2] at h1
  exact h1.trans (tsub_le_iff_left.2 hlt.le)

/-- **A chart change moves the chart reading of a law by nothing at radius `ρ`** (the chart variable
of the downward kernel). If almost every curve has its trace in a compact `K`, on which the charts
`f` and `g` are continuous and `r`-close with `r < ρ`, the two readings are `Near ρ 0`. -/
theorem near_chart_change (μ : Measure Curve) {f g : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hμ : ∀ᵐ γ ∂μ, γ.trace ⊆ K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hfm : AEMeasurable (fun γ : Curve => γ.map f) μ)
    (hgm : AEMeasurable (fun γ : Curve => γ.map g) μ) {r ρ : ℝ}
    (h : ∀ z ∈ K, sdist (f z) (g z) ≤ r) (hr : r < ρ) :
    Near ρ 0 (μ.map fun γ => γ.map f) (μ.map fun γ => γ.map g) := by
  have h0 : μ {γ : Curve | ρ ≤ dist (γ.map f) (γ.map g)} = 0 := by
    refine measure_mono_null (fun γ hγ => ?_) (ae_iff.1 hμ)
    have hγ' : ρ ≤ dist (γ.map f) (γ.map g) := hγ
    show ¬γ.trace ⊆ K
    intro hγK
    exact not_le.2 ((N8_2DownArc.dist_map_map_le hK hγK hf hg h).trans_lt hr) hγ'
  exact near_mono le_rfl (le_of_eq h0) (N8_2DownArc.near_map_self μ hfm hgm ρ)

section Code

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- The total evaluation of a chart code is continuous on the closed half-plane. -/
theorem eval_continuousOn' (F : C(N42_1ChartRead.K, Sph)) :
    ContinuousOn (N42_1ChartRead.eval F) (closure half) := by
  rw [continuousOn_iff_continuous_restrict]
  convert F.continuous using 1
  funext z
  simp [N42_1ChartRead.eval, z.2]

/-- **Close chart codes read a law `Near`** (code form of `near_chart_change`, for the chart codes
`C(closure half, Sph)` of `N42_1ChartRead` and their curve reading `mapCurve`). -/
theorem near_code_change (μ : Measure Curve) (hμ : ∀ᵐ γ ∂μ, γ.trace ⊆ closure half)
    (F G : C(N42_1ChartRead.K, Sph)) {r ρ : ℝ}
    (h : ∀ z : N42_1ChartRead.K, sdist (F z) (G z) ≤ r) (hr : r < ρ) :
    Near ρ 0 (μ.map (N42_1RecordOperations.mapCurve F))
      (μ.map (N42_1RecordOperations.mapCurve G)) := by
  have hKc : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have hev : ∀ (H : C(N42_1ChartRead.K, Sph)) (z : N42_1ChartRead.K),
      H z = N42_1ChartRead.eval H z := fun H z => by
    simp [N42_1ChartRead.eval, z.2]
  have hae : ∀ H : C(N42_1ChartRead.K, Sph), N42_1RecordOperations.mapCurve H =ᵐ[μ]
      fun γ : Curve => γ.map (N42_1ChartRead.eval H) := fun H => by
    filter_upwards [hμ] with γ hγ
    exact N42_1RecordOperations.mapCurve_eq (eval_continuousOn' H) (hev H) hγ
  have hmeas : ∀ H : C(N42_1ChartRead.K, Sph),
      Measurable (N42_1RecordOperations.mapCurve H) := fun H =>
    N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_congr (hae F), Measure.map_congr (hae G)]
  refine near_chart_change μ hKc hμ (eval_continuousOn' F) (eval_continuousOn' G)
    ((hmeas F).aemeasurable.congr (hae F)) ((hmeas G).aemeasurable.congr (hae G))
    (fun z hz => ?_) hr
  have e1 : N42_1ChartRead.eval F z = F ⟨z, hz⟩ := dif_pos hz
  have e2 : N42_1ChartRead.eval G z = G ⟨z, hz⟩ := dif_pos hz
  rw [e1, e2]
  exact h ⟨z, hz⟩

end Code

/-- The matched records at radius `ρ`: those whose codes are `ρ`-close. -/
def codeClose {Y : Type} [PseudoMetricSpace Y] (e : UpData → Y) (ρ : ℝ) :
    Set (UpData × UpData) :=
  {l | dist (e l.1) (e l.2) < ρ}

/-- **DownMatch from weak continuity on compact sets of almost full mass.** -/
theorem downMatch_of_compact_cont {k : ℝ} {Y : Type} [PseudoMetricSpace Y] (e : UpData → Y)
    {K : Y → Measure Curve} (hK : ∀ y, IsProbabilityMeasure (K y))
    (h : ∀ w : Wall, w.valid → w.top < 0 → ∀ ε : ℝ, 0 < ε → ∃ B : Set Y, IsCompact B ∧
      MeasurableSet (e ⁻¹' B) ∧ upLaw k w (e ⁻¹' B)ᶜ ≤ ENNReal.ofReal ε ∧
      ∀ y ∈ B, ContinuousAt (toPM K hK) y) :
    DownMatch k (fun r => K (e r)) (codeClose e) := by
  intro w hw ht ε hε
  obtain ⟨B, hB, hBm, hBc, hc⟩ := h w hw ht ε hε
  obtain ⟨ρ, hρ, hρn⟩ := exists_uniform_near_kernel hK hB hc hε
  refine ⟨ρ, hρ, e ⁻¹' B, hBm, hBc, fun l hl hl2 => ?_⟩
  have hd : dist (e l.2) (e l.1) < ρ := by
    rw [dist_comm]
    exact hl
  exact hρn (e l.2) hl2 (e l.1) hd

/-- **DownMatch from almost-everywhere weak continuity of the coded downward kernel.** -/
theorem downMatch_of_ae_cont {k : ℝ} {Y : Type} [MetricSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (e : UpData → Y)
    (he : Measurable e) {K : Y → Measure Curve} (hK : ∀ y, IsProbabilityMeasure (K y))
    (hfin : ∀ w : Wall, w.valid → IsFiniteMeasure (upLaw k w)) {C : Set Y}
    (hC : MeasurableSet C)
    (hCc : ∀ y ∈ C, ContinuousAt (toPM K hK) y)
    (hae : ∀ w : Wall, w.valid → w.top < 0 → ∀ᵐ r ∂upLaw k w, e r ∈ C) :
    DownMatch k (fun r => K (e r)) (codeClose e) := by
  refine downMatch_of_compact_cont e hK fun w hw ht ε hε => ?_
  haveI := hfin w hw
  have hν : ∀ᵐ y ∂(upLaw k w).map e, y ∈ C := (ae_map_iff he.aemeasurable hC).2 (hae w hw ht)
  obtain ⟨B, hBC, hB, hBε⟩ := exists_compact_of_ae ((upLaw k w).map e) hC hν hε
  have hBm : MeasurableSet B := hB.isClosed.measurableSet
  refine ⟨B, hB, he hBm, ?_, fun y hy => hCc y (hBC hy)⟩
  rw [← Set.preimage_compl, ← Measure.map_apply (μ := upLaw k w) he hBm.compl]
  exact hBε

/-- The coded matched family is measurable. -/
theorem measurableSet_codeClose {Y : Type} [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : UpData → Y} (he : Measurable e) (ρ : ℝ) :
    MeasurableSet (codeClose e ρ) :=
  measurableSet_lt ((he.comp measurable_fst).dist (he.comp measurable_snd)) measurable_const

end IGBlueprint.Lib.N8_2DownCont
