import IGBlueprint.Lib.N5_2FullBoundary
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N7_1Norm
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N4_5ZT

/-!
# Node 6.3: the equal-angle graphs of the altered field, for any lifetime

IG.tex 2378-2380: "In this field draw equal-angle graphs `A`, `B` from `0`, `y`." The altered word
of the terminal transfer need not be legal (its right cumulative on the altered interval is
`-2 - u`), and the graph `B` from `y` is generally not legal either, so both graphs may be killed.
This module provides the graphs for every lifetime:

* `aemeasurable_completed`: the completed trace of any flow line is almost everywhere measurable
  (the completed trace is a Borel function of the driving history, `N5_2.historyCurve_eq_completed`,
  and the history is a Borel function of the field, as in `N5_2.pathOf_boundary_all`);
* `exists_boundaryLine`: hence every root and angle carries a boundary line;
* `law_boundaryLine`: a boundary line, moved to its root, has the chordal law of its flow-line
  word (`N5_2.pathOf_boundary_all`, no legality);
* `exists_line_word`: for an ordered word `v`, a field with the law of `v` carries a boundary line
  from `0` with the chordal law of `v` itself (`N7_1N.norm_word`).
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N6_3Line
open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N5_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- **The completed trace of any flow line is almost everywhere measurable**, whatever its
lifetime. -/
theorem aemeasurable_completed {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} (hk : 0 < k)
    {b : Steps} {x θ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField}
    {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : IsFlowLine k b.value b.changes x θ P h η ζ) :
    AEMeasurable (fun ω => completedTrace (η ω) (ζ ω)) P := by
  let w := b.word k x θ
  have hw := word_ordered b k x θ
  have htr := ae_transient hk hw hF
  have hco := ae_continuousOn hF
  obtain ⟨h', F, W, VL, VR, B, hT, hC, hgen⟩ := hF
  have hS := signed_flow hC hgen
  obtain ⟨-, hC', -⟩ := hS
  obtain ⟨e, X, h₂, F₂, B₂, hP₂, hXm, hC₂, hr₂, hLaw⟩ :=
    N2_3.isCoupledLaw_data (N4_1.coupled_spec hk hw)
  let _ := hP₂
  have hdet : LP.HasFieldDeterminedHistories.{0} k w.xL w.xR w.ρL w.ρR :=
    Exist.Param12.hasFieldDeterminedHistories N2_3.theorem12 N2_3.theorem13 hk hw
  obtain ⟨Ψ, hΨ, g₁, -⟩ := Determination.exists_common_graph hdet hC' hC₂
  let G : HField → Curve := fun f => (historyCurve ((Ψ f).1, (Ψ f).2.1)).map (translate x)
  have hG : Measurable G :=
    (N61_1.measurable_cmap (continuous_translate _)).comp (measurable_historyCurve.comp
      ((measurable_fst.comp hΨ).prodMk (measurable_fst.comp (measurable_snd.comp hΨ))))
  refine (hG.comp hC'.2.1).aemeasurable.congr ?_
  filter_upwards [hco, htr, g₁, hC.1.2.2.2.2, hgen] with ω hc ht hg hp hη
  change (historyCurve ((Ψ (h' ω)).1, (Ψ (h' ω)).2.1)).map (translate x) =
    completedTrace (η ω) (ζ ω)
  rw [hg.1]
  change (historyCurve (ζ ω, (Ψ (h' ω)).2.1)).map (translate x) = completedTrace (η ω) (ζ ω)
  rw [historyCurve_eq_completed hη hp.2.2.2.1 hp.1 (regular_sub_any ⟨hc, ht⟩ x)
    (fun t ht => (hg.2 t ht).1)]
  have e := map_translate_ct (regular_sub_any ⟨hc, ht⟩ x) (-x)
  have e2 : (fun t => (η ω t - (x : ℂ)) - ((-x : ℝ) : ℂ)) = η ω := by
    funext t
    push_cast
    ring
  have e3 : (-((-x : ℝ) : ℂ)) = (x : ℂ) := by
    push_cast
    ring
  rw [e2, e3] at e
  exact e

/-- **Every root and angle carries a boundary line**, whatever the lifetime of its flow line. -/
theorem exists_boundaryLine {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : 0 < k) {b : Steps}
    (hb : b.valid) (x θ : ℝ) {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField}
    (hh : IsGFFWithBoundaryData P h b.value b.changes) :
    ∃ X : Ω → Curve, BoundaryLine k b x θ P h X := by
  obtain ⟨η, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk hb (x := x) (θ := θ) hh
  exact ⟨_, aemeasurable_completed hk hF, η, ζ, hF, Eventually.of_forall fun _ => rfl⟩

/-- **The law of a boundary line**: moved to its root, it has the chordal law of its flow-line
word, with no legality assumption. -/
theorem law_boundaryLine {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : 0 < k) {b : Steps}
    {x θ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {A : Ω → Curve}
    (hA : BoundaryLine k b x θ P h A) :
    P.map (fun ω => (A ω).map (translate (-x))) = chordal k (b.word k x θ) := by
  obtain ⟨h', -, hP⟩ := pathOf_boundary_all hk hA
  rw [← N4_5ZT.paired_fst hk (word_ordered b k x θ), ← hP.2,
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hP.1]
  rfl

/-- **The graph from the origin of a word's field**: for an ordered word `v`, a field with the
law of `v` carries a boundary line from `0` whose law is the chordal law of `v`. -/
theorem exists_line_word {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ordered) :
    ∃ X : HField → Curve, BoundaryLine k (N7_1H.stepsOf k v) 0 0 (v.field k) id X ∧
      (v.field k).map X = chordal k v := by
  have : IsProbabilityMeasure (v.field k) := N7_1F.isProb_word k v
  have hh : IsGFFWithBoundaryData (v.field k) id (N7_1H.stepsOf k v).value
      ((N7_1H.stepsOf k v).changes : Set ℝ) := by
    show IsGFFWithBoundaryData (v.field k) id (v.heights k) (N7_1H.marksF v : Set ℝ)
    rw [N7_1H.coe_marksF]
    exact N7_1F.gff_word k v
  obtain ⟨X, hX⟩ := exists_boundaryLine hk (N7_1H.stepsOf_valid k v) 0 0 hh
  refine ⟨X, hX, ?_⟩
  have hl := law_boundaryLine hk hX
  simp only [N7_1L.map_translate_zero] at hl
  rw [hl]
  exact (N7_1N.norm_word hk hv).2.2

end IGBlueprint.Lib.N6_3Line
