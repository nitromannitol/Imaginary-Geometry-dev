import IGBlueprint.Lib.N59_2ParametricArc
import IGBlueprint.Lib.N59_2SimpleJoin
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N5_4ActualCorridor
import IGBlueprint.Lib.N27_1_TrimCurve
import IGBlueprint.Lib.N27_1_LastJoin

/-! 27.1: simple reachability is transitive. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N59_2

theorem ReachStep {D : Set ℂ} {x y z : ℂ} (ha : simpleReach D x y) (hb : simpleReach D y z)
    (hne : x ≠ z) :
    simpleReach D x z := by

  obtain ⟨a, has, a0, a1, hat⟩ := ha
  obtain ⟨b, hbs, b0, b1, hbt⟩ := hb
  by_cases hz : b.finish ∈ a.trace
  · obtain ⟨t, ht, htz⟩ := hz
    have ht0 : 0 < t := by
      rcases ht.1.eq_or_lt with h | h
      · exfalso
        apply hne
        have e : pt x = pt z := by
          rw [← a0, ← b1, ← htz, ← h]
          rfl
        exact OnePoint.coe_injective e
      · exact h
    obtain ⟨c, hc, cs, cf, -, csub⟩ := TrimCurve has le_rfl ht.2 ht0
    exact ⟨c, hc, cs.trans a0, by rw [cf, htz, b1], csub.trans hat⟩
  · obtain ⟨u, hu, t, ht, htu, hint⟩ := LastJoin has hbs (a1.trans b0.symm) hz
    obtain ⟨d, hd, ds, df, dtr, dsub⟩ := TrimCurve hbs hu.1 le_rfl hu.2
    rcases ht.1.eq_or_lt with h0 | h0
    · refine ⟨d, hd, ?_, df.trans b1, dsub.trans hbt⟩
      rw [ds, ← htu, ← h0]
      exact a0
    · obtain ⟨c, hc, cs, cf, ctr, csub⟩ := TrimCurve has le_rfl ht.2 h0
      have hj : c.finish = d.start := by rw [cf, ds, htu]
      have hdis : c.trace ∩ d.trace = {c.finish} := by
        rw [cf]
        refine Subset.antisymm ?_ ?_
        · rw [← hint, dtr]
          exact inter_subset_inter_left _ csub
        · rintro q rfl
          refine ⟨?_, ?_⟩
          · rw [ctr]
            exact ⟨t, ⟨h0.le, le_rfl⟩, rfl⟩
          · rw [dtr]
            exact ⟨u, ⟨le_rfl, hu.2.le⟩, htu.symm⟩
      obtain ⟨hs, hst, hfin, htrace⟩ := N59_2.simple_join_trace hc hd hj hdis
      refine ⟨Curve.join c d, hs, hst.trans (cs.trans a0), hfin.trans (df.trans b1), ?_⟩
      rw [htrace]
      exact union_subset (csub.trans hat) (dsub.trans hbt)

end IGBlueprint.Lib.N27_1
