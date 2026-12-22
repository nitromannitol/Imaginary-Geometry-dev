import IGBlueprint.Lib.N27_4_ReturnBranch
import IGBlueprint.Lib.N27_4_ReturnData

/-! A contact outside a trimmed prefix is read strictly later on the branch (Node 27.4, card 103). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem return_gap {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (h0 : p.first = 0) (h1 : p.last = 1) (hc : halfChord c) (hs : c.Simple)
    {B Q : Stage} (hb : ReturnBranch p B Q) {s : ℝ≥0} {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hh : c.run u ∈ B.path.trace)
    (hout : value (c.run u) ∉ B.track s) :
    ∃ r : ℚ, 0 < r ∧ (∃ t ≤ (r : ℝ).toNNReal, B.η s = chartRead p.chart Q t) ∧
      ∃ tv : ℝ≥0, (r : ℝ).toNNReal < tv ∧ ∃ z : ℝ, Q.η tv = (z : ℂ) ∧
        p.chart (realPt z) = c.run u := by
  have hg := isReadChart_of_pocket hp h0 h1 hc
  obtain ⟨bg, bW, b0, bl, bs, bh, bi⟩ := hb.physical
  have hne : c.run u ≠ pole := fun h => by
    have h2 : c.run 1 = pole := hc.2.1
    exact absurd (hs ⟨hu.1.le, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans h2.symm)) hu.2.ne
  have hv : pt (value (c.run u)) = c.run u := N74_1Full.pt_value hne
  obtain ⟨s', hs'⟩ := exists_eta_eq_of_mem_trace bg bl (x := value (c.run u)) (by
    rw [hv]
    exact hh)
  obtain ⟨t, ht, -⟩ := exists_chart_time hg bg hb.generated hb.life hb.inside hb.read s
  obtain ⟨tv, -, h2, r, hr1, hr2⟩ := exists_later_chart_time hg bg hb.generated hb.life hb.inj
    hb.inside hb.read ht (s' := s') (by
      rw [hs']
      exact hout)
  have hr0 : (0 : ℝ) < r := (NNReal.coe_nonneg t).trans_lt hr1
  obtain ⟨z, -, -, z3, z4⟩ := exists_real_value_at_return hp h0 h1 hc hs hb.generated hb.life hu
    (h2.symm.trans hs')
  refine ⟨r, by exact_mod_cast hr0, ⟨t, ?_, ht⟩, tv, ?_, z, z3, z4⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0.le]
    exact hr1.le
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr0.le]
    exact hr2

end IGBlueprint.Lib.N27_4
