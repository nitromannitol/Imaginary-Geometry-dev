import IGBlueprint.Lib.CurveMeasBase
import IGBlueprint.Lib.WindSwap

/-!
# Borel facts about curves: winding sets

The loops that wind `n` times about `w` form a relatively open subset of the closed loops
(`winds_of_near`), hence a Borel set (`measurableSet_winds`). The rest is in `CurveMeasBase`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.CurveMeas

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.WindSwap

attribute [local instance] CurveBorel.sphMetric

/-- A closed curve near a winding loop winds equally. -/
theorem winds_of_near {c : Curve} {w : ℂ} {n : ℤ} (h : c.winds w n) :
    ∃ δ > 0, ∀ c' : Curve, dist c c' < δ → c'.start = c'.finish → c'.winds w n := by
  rw [winds_iff] at h
  obtain ⟨δ, hδ, hcl⟩ := rw_of_close c.rep.continuous h
  refine ⟨δ, hδ, fun c' hc' hse => ?_⟩
  rw [← ofRaw_rep c] at hc'
  obtain ⟨g, hg, hgc⟩ := exists_close c.rep c' δ hc'
  have hg01 : g 0 = g 1 := by
    rw [← N4_3Rep.start_ofRaw g, ← N4_3Rep.finish_ofRaw g, hg]; exact hse
  have hRg : RW g w n := hcl g g.continuous hg01 fun u => (dist_le_sdist _ _).trans_lt (hgc u)
  rw [winds_iff]
  have hm : matchCost g c'.rep = 0 := by
    rw [matchCost_comm, ← hg]; exact N17_2Rev.matchCost_rep_ofRaw g
  exact rw_of_matchCost hm hRg

theorem measurableSet_winds (w : ℂ) (n : ℤ) : MeasurableSet {c : Curve | c.winds w n} := by
  have hδ : ∀ c : Curve, ∃ δ > 0, c.winds w n →
      ∀ c' : Curve, dist c c' < δ → c'.start = c'.finish → c'.winds w n := by
    intro c
    by_cases hc : c.winds w n
    · obtain ⟨δ, hδ, h⟩ := winds_of_near hc
      exact ⟨δ, hδ, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hc⟩
  choose δ hδpos hδ using hδ
  set O := ⋃ c ∈ {c : Curve | c.winds w n}, Metric.ball c (δ c)
  have hO : IsOpen O := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have e : {c : Curve | c.winds w n} = {c : Curve | c.start = c.finish} ∩ O := by
    ext c'
    constructor
    · intro h
      exact ⟨h.1, mem_biUnion h (Metric.mem_ball_self (hδpos c'))⟩
    · rintro ⟨hse, hO'⟩
      obtain ⟨c, hc, hb⟩ := mem_iUnion₂.1 hO'
      exact hδ c hc c' (by rw [dist_comm]; exact hb) hse
  rw [e]
  exact isClosed_loops.measurableSet.inter hO.measurableSet

end IGBlueprint.Lib.CurveMeas
