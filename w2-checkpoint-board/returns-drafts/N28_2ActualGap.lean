import IGBlueprint.Lib.N28_2JordanChart
import IGBlueprint.Lib.N28_2GapAccess
import IGBlueprint.Lib.N28_2ClosureJump
import IGBlueprint.Lib.N30_1PastGeometry

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- At an actual closed loop followed by a nonrepeating segment, the
retained interval from 28.1 furnishes physical gap points and the
whole open radial-side access needed to reach the old inside. The
jump at the old base is the actual conic return height. -/
theorem actual_return_gap {a : PlaneRay} {u s t : ℝ}
    (hg : a.geometricTo t) (hclose : a.closes u s) (hst : s < t)
    (hRule : a.intervalRule s) (hrep : ¬ a.repeats s t) (hinj : InjOn a.η (Icc s t)) :
    let r := a.inward s
    let d := (t-s).toNNReal
    let e := if a.X s = 0 then Side.left else Side.right
    ∃ ε ∈ Ioo (0 : ℝ) fullTurn, ∀ x ∈ Ioo 0 ε,
      let z := cis (a.w s-e.sign*x)
      a.inv s (pt z) ∉ pt '' (a.η '' Icc s t) ∧
      ∃ δ > 0, ball z δ ∩ D ⊆ r.dom d := by
  intro r d e
  have hgs := N30_1PastGeometry.geometricTo_mono hg hst.le
  have hi := closure_chart_injective hgs hclose
  have hret := hRule.2.1 t hst hrep hinj
  obtain ⟨ε,hε,hgap⟩ := retained_physical_gap hst hg hret hi
  obtain ⟨ε',hε',hret',hord⟩ := hret
  let δ := min ε ε'
  have hδ : δ ∈ Ioo (0 : ℝ) fullTurn :=
    ⟨lt_min hε.1 hε'.1,(min_le_left _ _).trans_lt hε.2⟩
  refine ⟨δ,hδ,?_⟩
  intro x hx
  let z := cis (a.w s-e.sign*x)
  have hx1 : x ∈ Ioo 0 ε := ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
  have hx2 : x ∈ Ioo 0 ε' := ⟨hx.1,hx.2.trans_le (min_le_right _ _)⟩
  have hgd : (d : ℝ) = t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  have hstep := (hg.2.2.2 s hst.le).2.2.2 d (by rw [hgd]; linarith)
  have hrc : ContinuousOn r.tip (Icc 0 d) := by
    apply (hg.2.2.2 s hst.le).2.2.1.mono
    intro q hq
    change s+(q : ℝ) ≤ t
    have hh : (q : ℝ) ≤ d := hq.2
    rw [hgd] at hh
    linarith
  exact ⟨(hgap x hx1).2,retained_gap_open_access hstep.1 hrc (hret' x hx2).1 (hret' x hx2).2⟩

end IGBlueprint.Lib.N28_2
