import IGBlueprint.S03
import IGBlueprint.S07
import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N14_1
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N12_1FinEnd
import IGBlueprint.Lib.N26_3FinStop
import IGBlueprint.Lib.N78_MyfWrd
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.N16_1FinRev

/-! Proof of the statements of `Challenge.lean` from the library. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint

/-! ## Statement definitions

Mathlib's `Measure.map` of a map which is not a.e. measurable is not `0`, and `Classical.epsilon` returns something
even when nothing has the property. So the theorems also say that what the definitions above choose exists, and that
what they push forward is a.e. measurable. -/

namespace IGBlueprintAudit.II1_1

/-- For the word `w`: there is exactly one stage law, so `stageLaw q w` is it; almost every stage has a path which is a
curve, and `Stage.path` is a.e. measurable. -/
def LawExists (q : ℝ) (w : Word) : Prop :=
  (∃! μ, IsStageLaw q w μ) ∧
  (∀ᵐ a ∂stageLaw q w, ∃ p : RawCurve, ∀ u : unitInterval, p u = a.fromTime u) ∧
  AEMeasurable Stage.path (stageLaw q w)

/-- Reading the curves of `μ` through `f`: almost every image is a curve, and the map is a.e. measurable. -/
def Reads (f : SphereMap) (μ : Measure Curve) : Prop :=
  (∀ᵐ c ∂μ, ∃ p : RawCurve, ∀ u : unitInterval, p u = f (c.run u)) ∧
  AEMeasurable (fun c : Curve => c.map f) μ

/-- Every curve has a representative of constant clock speed (chosen by `Curve.rep`), the distance does not depend on
the representative, and reversal is a curve and is measurable. -/
def CurveChoices : Prop :=
  (∀ c : Curve, ∃ p : RawCurve, Curve.ofRaw p = c ∧ ∀ t, Curve.clock p t = (t : ℝ) * Curve.clock p 1) ∧
  (∀ p q : RawCurve, Curve.fd (Curve.ofRaw p) (Curve.ofRaw q) = matchCost p q) ∧
  (∀ c : Curve, ∃ p : RawCurve, ∀ u : unitInterval, p u = c.run (1 + (0 - 1) * (u : ℝ))) ∧
  Measurable (fun c : Curve => c.rev)

/-- The same for everything which `AdjacentReversal k a b` uses. -/
def Certified (k a b : ℝ) : Prop :=
  LawExists k (.adjacent a b) ∧ LawExists k (.adjacent b a) ∧
  Reads exchange (adjLaw k b a) ∧
  Reads antiExchange (backwards (adjLaw k a b)) ∧
  ∀ U x y f, ChordChart f U x y → Reads f (adjLaw k a b) ∧ Reads (f ∘ exchange) (adjLaw k b a)

end IGBlueprintAudit.II1_1

open IGBlueprintAudit.II1_1

/-! ## Lemmas for the proofs -/

namespace IGBlueprintAudit.II1_1

theorem lawExists {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered) : LawExists q w := by
  have hu := IGBlueprint.Lib.N2_3.existsUnique_isStageLaw hq hw
  have hS : IsStageLaw q w (stageLaw q w) := Classical.epsilon_spec hu.exists
  refine ⟨hu, ?_, IGBlueprint.Lib.N61_1.aemeasurable_path_of hS⟩
  obtain ⟨e, X, ⟨-, -, hae⟩, hXa, hlaw⟩ := hS
  have hgood : ∀ᵐ a ∂stageLaw q w, a ∈ IGBlueprint.Lib.PathMeasurable.good := by
    rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ IGBlueprint.Lib.PathMeasurable.good) hXa
      IGBlueprint.Lib.PathMeasurable.measurableSet_good]
    filter_upwards [hae] with ω h
    exact IGBlueprint.Lib.PathMeasurable.good_of_generated h.2
  filter_upwards [hgood] with a ha
  exact ⟨⟨fun u => a.fromTime u,
    (IGBlueprint.Lib.PathMeasurable.fromTime_continuousOn_good ha).comp_continuous
      continuous_subtype_val Subtype.prop⟩, fun _ => rfl⟩

theorem reads_of_continuous {f : SphereMap} (hf : Continuous f) (μ : Measure Curve) : Reads f μ :=
  ⟨ae_of_all _ fun c => ⟨⟨fun u => f (c.run u),
      hf.comp ((IGBlueprint.Lib.N17_2Window.continuous_run c).comp continuous_subtype_val)⟩, fun _ => rfl⟩,
    (IGBlueprint.Lib.N26_3Fin.measurable_mapCurve hf).aemeasurable⟩

theorem reads_chart {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ordered) {f : SphereMap}
    (hf : ContinuousOn f (closure half)) : Reads f (chordal k v) := by
  refine ⟨?_, IGBlueprint.Lib.N14_1.aemeasurable_map_chordal hk hv hf⟩
  filter_upwards [IGBlueprint.Lib.N3_2.ae_trace hk hv] with c hc
  exact ⟨⟨fun u => f (c.run u), hf.comp_continuous
    ((IGBlueprint.Lib.N17_2Window.continuous_run c).comp continuous_subtype_val)
    (fun u => hc ⟨u, u.2, rfl⟩)⟩, fun _ => rfl⟩

theorem curveChoices : CurveChoices := by
  refine ⟨fun c => IGBlueprint.Lib.N4_3Rep.hasRep c, IGBlueprint.Lib.CurveBorel.fd_ofRaw,
    fun c => ?_, IGBlueprint.Lib.N12_1Fin.measurable_rev⟩
  have h : Continuous fun u : unitInterval => c.run (1 + (0 - 1) * (u : ℝ)) :=
    (IGBlueprint.Lib.N17_2Window.continuous_run c).comp (by fun_prop)
  exact ⟨⟨_, h⟩, fun _ => rfl⟩

theorem certified {k : ℝ} (hk : 0 < k) (a b : ℝ) : Certified k a b := by
  have hab := IGBlueprint.Lib.N78_Myf.adjacent_ordered a b
  have hba := IGBlueprint.Lib.N78_Myf.adjacent_ordered b a
  refine ⟨lawExists hk hab, lawExists hk hba,
    reads_of_continuous IGBlueprint.Lib.N17_2Rev.continuous_exchange _,
    reads_of_continuous IGBlueprint.Lib.N3_2.continuous_antiExchange _, fun U x y f hf => ?_⟩
  have hc : ContinuousOn f (closure half) := hf.1.2
  exact ⟨reads_chart hk hab hc, reads_chart hk hba (hc.comp
    IGBlueprint.Lib.N17_2Rev.continuous_exchange.continuousOn IGBlueprint.Lib.N17_2Raw.mapsTo_exchange)⟩

end IGBlueprintAudit.II1_1

/-! ## Theorems -/

theorem IGBlueprintAudit.ii_1_1_below_four (k a b : ℝ) (hk : flowing k) (ha : -2 < a) (hb : -2 < b) :
    AdjacentReversal k a b ∧ CurveChoices ∧ Certified k a b := by
  exact ⟨IGBlueprint.n3_2 k a b hk ha hb, curveChoices, certified hk.1 a b⟩

theorem IGBlueprintAudit.ii_1_1_at_four :
    CurveChoices ∧
    (∀ a b : ℝ, -2 < a → -2 < b → AdjacentReversal 4 a b ∧ Certified 4 a b) ∧
    ∀ w : Word, w.legal → w.atMostOne →
      reverseLaw (chordal 4 w) = chordal 4 w.check ∧
      LawExists 4 w ∧ LawExists 4 w.check ∧
      Reads exchange (backwards (chordal 4 w)) ∧ Measurable changeEnds := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  refine ⟨curveChoices, fun a b ha hb => ⟨IGBlueprint.n7_1.1 a b ha hb, certified h4 a b⟩, fun w hw h1 => ?_⟩
  exact ⟨(IGBlueprint.n7_1.2.1 w hw h1).2, lawExists h4 hw.1,
    lawExists h4 (IGBlueprint.Lib.N7_1K.ordered_check hw.1),
    reads_of_continuous IGBlueprint.Lib.N17_2Rev.continuous_exchange _,
    IGBlueprint.Lib.N16_1Fin.measurable_changeEnds⟩
