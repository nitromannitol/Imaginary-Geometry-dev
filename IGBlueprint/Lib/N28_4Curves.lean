import IGBlueprint.S24Order
import IGBlueprint.Lib.CurveMeasCore

/-! Equality of tails of curves is a symmetric Borel relation. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N28_4

open IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.CurveBorel

theorem sameTail_symm {c d : Curve} (h : c.sameTail d) : d.sameTail c := by
  obtain ⟨s, hs, t, ht, heq⟩ := h
  exact ⟨t, ht, s, hs, heq.symm⟩

attribute [local instance] sphMetric sph_secondCountable

/-- **Equality of tails is Borel.** -/
theorem measurableSet_sameTail : MeasurableSet {x : Curve × Curve | x.1.sameTail x.2} := by
  haveI : PolishSpace RawCurve := inferInstance
  let J : ℕ → Set ℝ := fun n => Icc (1 / (n + 3 : ℝ)) (1 - 1 / (n + 3 : ℝ))
  let R : ℕ → Set (RawCurve × RawCurve) := fun n =>
    {g | ∃ q : J n × J n, Curve.ofRaw (partOf g.1 q.1 1) = Curve.ofRaw (partOf g.2 q.2 1)}
  have hR : ∀ n, IsClosed (R n) := by
    intro n
    haveI : CompactSpace (J n) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hcl : IsClosed {y : (RawCurve × RawCurve) × (J n × J n) |
        Curve.ofRaw (partOf y.1.1 y.2.1 1) = Curve.ofRaw (partOf y.1.2 y.2.2 1)} := by
      refine isClosed_eq ?_ ?_
      · exact continuous_ofRaw.comp (continuous_partOf.comp
          ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
              continuous_const)))
      · exact continuous_ofRaw.comp (continuous_partOf.comp
          ((continuous_snd.comp continuous_fst).prodMk
            ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).prodMk
              continuous_const)))
    have himg : R n = Prod.fst '' {y : (RawCurve × RawCurve) × (J n × J n) |
        Curve.ofRaw (partOf y.1.1 y.2.1 1) = Curve.ofRaw (partOf y.1.2 y.2.2 1)} := by
      ext g
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨(g, q), hq, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, hy⟩
    rw [himg]
    exact isClosedMap_fst_of_compactSpace _ hcl
  have hset : {x : Curve × Curve | x.1.sameTail x.2} =
      ⋃ n, (fun x : Curve × Curve => (x.1.rep, x.2.rep)) ⁻¹' R n := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨s, hs, t, ht, heq⟩
      have hpos : 0 < min (min s (1 - s)) (min t (1 - t)) :=
        lt_min (lt_min hs.1 (sub_pos.2 hs.2)) (lt_min ht.1 (sub_pos.2 ht.2))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      have h3 : 1 / (n + 3 : ℝ) ≤ min (min s (1 - s)) (min t (1 - t)) := by
        refine le_trans ?_ hn.le
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      simp only [le_min_iff] at h3
      refine ⟨n, (⟨s, h3.1.1, by linarith [h3.1.2]⟩, ⟨t, h3.2.1, by linarith [h3.2.2]⟩), ?_⟩
      show Curve.ofRaw (partOf x.1.rep s 1) = Curve.ofRaw (partOf x.2.rep t 1)
      rw [← part_eq_partOf, ← part_eq_partOf]
      exact heq
    · rintro ⟨n, q, hq⟩
      have h0 : (0 : ℝ) < 1 / (n + 3 : ℝ) := by positivity
      refine ⟨q.1, ⟨h0.trans_le q.1.2.1, by linarith [q.1.2.2]⟩,
        q.2, ⟨h0.trans_le q.2.2.1, by linarith [q.2.2.2]⟩, ?_⟩
      rw [part_eq_partOf, part_eq_partOf]
      exact hq
  rw [hset]
  refine MeasurableSet.iUnion fun n => (hR n).measurableSet.preimage ?_
  exact (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
    (CurveRepMeasurable.measurable_rep.comp measurable_snd)

end IGBlueprint.Lib.N28_4
