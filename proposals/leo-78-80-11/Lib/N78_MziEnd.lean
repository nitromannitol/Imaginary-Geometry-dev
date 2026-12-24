import IGBlueprint.Lib.N78_MziWld
import IGBlueprint.Lib.N78_MziMea

/-!
# Node 78.1, `cx_mass`: the step `WorldStepC joinedH`

`condH`: the seed line of the field runs along the boundary line from its first contact on, and the held line lands on the wall with gap zero. `reads_condH`: the landings of the
two rays with gap zero give it (`N78_Myv.mergeJ`, `wallStep`). **`worldStepH : WorldStepC joinedH`**.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzi
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxv (near flag_other)
open IGBlueprint.Lib.N78_Mzd (WorldStepC joinedH HeldZero)
open IGBlueprint.Lib.N78_Myv (Jd joined_meas mergeJ)

attribute [-instance] IGBlueprint.curveTopology

/-- The condition of the two lines, on the seeds. -/
def condH : FCond := fun p j n z₁ z₂ h =>
  Jd (graphPath p.q (movingWord p j) h) (seedCurve p.q (movingWord p j) z₁ 0 h) ∧ ∃ y : ℝ, GapLands z₂ (seedLine p.q (movingWord p j) z₂ (turn p j (flag j (!n))) h) y

theorem reads_condH : Reads condH where
  meas p hp j n z₁ z₂ hz₁ hz₂ := by
    have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
    have hGm : Measurable (graphPath p.q (movingWord p j)) := (N78_Mpk.given_chord ⟨hp.1.1, hp.1.2.le⟩ (N5_2.ready_of_legal (N78_Mpk.moving_legal hp j))).1
    have h1 : NullMeasurableSet {h | Jd (graphPath p.q (movingWord p j) h) (seedCurve p.q (movingWord p j) z₁ 0 h)} ((movingWord p j).field p.q) :=
      (hGm.aemeasurable.prodMk (N78_Mpk.seed_good hk (movingWord p j) hz₁ 0).2).nullMeasurable joined_meas
    exact h1.inter (gapLands_null hk (movingWord p j) hz₂ _)
  holds p hp j n z₁ z₂ hz₁ hz₂ κ hκ hν hc := by
    filter_upwards [mergeJ p hp j n z₁ hz₁ κ hκ hν hc, wallStep p hp j (!n) (turn p j (flag j (!n))) z₂ hz₂ κ hκ hν hc, hc] with X a1 a2 a3
    filter_upwards [a1, a2, a3.1] with h b1 b2 b3 c₁ c₂ d₁ d₂ e₁ e₂
    refine ⟨?_, b2 c₂ d₂.1 d₂.2 e₂⟩
    rw [b3]; exact b1 c₁ d₁.1 d₁.2 e₁

theorem gives_joinedH : Gives condH joinedH := fun p e j x h hs hh => by
  obtain ⟨h1, h2⟩ := hh
  rw [flag_other hs] at h2
  exact ⟨h1.2, h2⟩

/-- **`WorldStepC joinedH`** of node 78.1. -/
theorem worldStepH : WorldStepC joinedH := worldStepC_of reads_condH gives_joinedH

end IGBlueprint.Lib.N78_Mzi
