import IGBlueprint.S40Dictionary
import IGBlueprint.S05
import IGBlueprint.S04Local
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1ZipAccess
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N40_1_MappedStage

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

/-! An available step keeps the chart continuous, inside the half plane and attached to the end of the past. -/

theorem NextChart (d : SwitchState) (k : ℝ) (i : Switch) (h : (ContinuousOn d.chart (closure half) ∧ MapsTo d.chart half half ∧
      d.past.finish = d.chart (pt 0)) ∧
    (d.runs k i.1 → let a := d.strand k i.1; a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ 0 < a.life)) (hi : d.available k i) :
    let d := SwitchState.step k d i
    ContinuousOn d.chart (closure half) ∧ MapsTo d.chart half half ∧
      d.past.finish = d.chart (pt 0) := by
  intro d'
  have hr : d.runs k i.1 := hi.1
  have hpos : 0 < i.2 d.record (d.strand k i.1) := hi.2.1
  have hlt : i.2 d.record (d.strand k i.1) < (d.strand k i.1).life := hi.2.2.1
  have ha := h.2 hr
  obtain ⟨a, haa⟩ : ∃ a : Stage, d.strand k i.1 = a := ⟨_, rfl⟩
  rw [haa] at hpos hlt ha
  have hτ : i.2 d.record a ≠ ⊤ := ne_top_of_lt hlt
  have hm : min (i.2 d.record a) a.life = i.2 d.record a := min_eq_left hlt.le
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, t = (i.2 d.record a).toNNReal := ⟨_, rfl⟩
  have htτ : (t : ℝ≥0∞) = i.2 d.record a := by rw [ht, ENNReal.coe_toNNReal hτ]
  have ht0 : 0 < t := ENNReal.coe_pos.1 (htτ ▸ hpos)
  have htl : (t : ℝ≥0∞) ≤ a.life := htτ ▸ hlt.le
  have C := N42_1ClosedChart.zipChart_closed ha.1 ha.2.1 ha.2.2.1 ht0 htl
  have Z := N42_1ZipAccess.zip_access ha.1 ha.2.1 ha.2.2.1 ht0 htl
  have M := MappedStage a ha.1 d.chart h.1.1
  have hmt : ¬ min (i.2 d.record a) a.life = ⊤ := by rw [hm]; exact hτ
  have hstep : d' = d.advance k i a := by
    show SwitchState.step k d i = _
    rw [← haa]
    exact if_pos hr
  have e : d'.chart = d.chart ∘ a.zipChart t ∧
      d'.past = d.past.join ((a.segment t).map d.chart) := by
    have hs : (min (i.2 d.record a) a.life).toNNReal = t := by rw [hm, ht]
    rw [hstep]
    unfold SwitchState.advance
    dsimp only
    rw [if_neg hmt, ← hs]
    exact ⟨rfl, rfl⟩
  have hinc : d.past.finish = ((a.segment t).map d.chart).start := by rw [h.1.2.2, (M.2 t).1]
  rw [e.1, e.2]
  refine ⟨h.1.1.comp C.1 C.2.1, h.1.2.1.comp Z.1, ?_⟩
  rw [N1_1.join_finish _ _ hinc, (M.2 t).2.1]
  show d.chart (pt (a.η t)) = d.chart (a.zipChart t (pt 0))
  rw [C.2.2.2.1]

end IGBlueprint.Lib.N40_1
