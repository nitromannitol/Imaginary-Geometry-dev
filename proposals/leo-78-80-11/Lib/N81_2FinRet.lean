import IGBlueprint.Lib.N81_2FinIni
import IGBlueprint.Lib.N77_5RayOuter

/-!
# Node 81.2: measurability of the retained data and of the single-tip event, from 77.2

Taken over from `81.2/Root81_2Initial4.lean` of the other group (lines 5896 to 5951), text and names unchanged; what the library has already is left out.
-/

section RetMod
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Root812I
open IGBlueprint IGBlueprint.Lib IGBlueprint.SelSupplier3 IGBlueprint.Lib.N77_5RayMeas

theorem retained_meas_of (h772 : T77_2) : RetainedMeas := by
  intro p hp P hP s t
  have := hP.1
  have h0 : ∀ᵐ x ∂(if false = true then P.map directedReverse else P), stubGeometry x.1 ∧ stubGeometry x.2 :=
    (h772 p P hp hP false).1
  have h1 : ∀ᵐ x ∂(if true = true then P.map directedReverse else P), stubGeometry x.1 ∧ stubGeometry x.2 :=
    (h772 p P hp hP true).1
  rw [if_neg Bool.false_ne_true] at h0
  rw [if_pos rfl] at h1
  have hrm : Measurable directedReverse :=
    (continuous_invertedReverse.measurable.comp measurable_fst).prodMk
      (continuous_invertedReverse.measurable.comp measurable_snd)
  have h : ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1) := by
    filter_upwards [hP.2.1, h0, ae_of_ae_map hrm.aemeasurable h1] with x a b c using ⟨a.1, b.1, c.1⟩
  exact (aemeasurable_orderedPrefix P measurable_fst h s).prodMk
    ((aemeasurable_orderedPrefix_reverse P measurable_fst h t).prodMk
      (aemeasurable_turns P measurable_fst h s t))


def StubMeasurability : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → ∀ s t : ℝ,
    AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) P ∧
    NullMeasurableSet {x : DirectedPair | singleEnds x.1 s t} P

theorem stub_measurability_of (h772 : T77_2) : StubMeasurability := by
  intro p hp P hP s t
  refine ⟨retained_meas_of h772 p hp P hP s t, ?_⟩
  have := hP.1
  have h0 : ∀ᵐ x ∂(if false = true then P.map directedReverse else P), stubGeometry x.1 ∧ stubGeometry x.2 :=
    (h772 p P hp hP false).1
  have h1 : ∀ᵐ x ∂(if true = true then P.map directedReverse else P), stubGeometry x.1 ∧ stubGeometry x.2 :=
    (h772 p P hp hP true).1
  rw [if_neg Bool.false_ne_true] at h0
  rw [if_pos rfl] at h1
  have hrm : Measurable directedReverse :=
    (continuous_invertedReverse.measurable.comp measurable_fst).prodMk
      (continuous_invertedReverse.measurable.comp measurable_snd)
  have h : ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1) := by
    filter_upwards [hP.2.1, h0, ae_of_ae_map hrm.aemeasurable h1] with x a b c using ⟨a.1, b.1, c.1⟩
  exact (nullMeasurableSet_singleTip P measurable_fst h s).inter
    ((nullMeasurableSet_singleTip_reverse P measurable_fst h t).inter
      (nullMeasurableSet_cap_lt_outer P measurable_fst h (s:ℝ) (t:ℝ)))


end IGBlueprint.Root812I
end RetMod
