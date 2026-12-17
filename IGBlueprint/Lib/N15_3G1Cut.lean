import IGBlueprint.S02Field
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N25_2Markov
import IGBlueprint.Lib.N25_2CM
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.CurveBorel
import InteractingSLE.Frozen.Spec.existsUnique_isBoundedHarmonicExtension_forceBoundaryData

/-!
# Traces and first times of curves, for the 15.3 chain

Copies of the trace and first-time lemmas of `Lib/N37_3G1` that the 15.3 chain uses
(`trace_ofRaw`, `firstTime_mem`, `firstTime_le`, `trace_through_subset`, with their helpers).
`Lib/N37_3G1` imports `IGBlueprint.Inherited`, whose imports lead to S19. This file keeps
`N37_3G1`'s other imports that do not lead to S19, so the modules of the 15.3 chain see the same
declarations as before, except those of `Inherited` and `Lib/N37_3`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_3G1Cut

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N37_3

attribute [local instance] sphMetric sph_secondCountable

/-! ### Traces of curves -/

theorem range_subset_of_matchCost {f g : RawCurve} (h : matchCost f g = 0) :
    range f ⊆ range g := by
  rintro _ ⟨u, rfl⟩
  have hc : IsClosed (range g) := (isCompact_range g.continuous).isClosed
  refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨e, he⟩ := exists_mc_lt (show matchCost f g < ε by rw [h]; exact hε)
  exact ⟨g (e u), ⟨_, rfl⟩,
    (dist_le_sdist _ _).trans_lt ((le_mc f g e u).trans_lt he)⟩

theorem trace_eq_range (c : Curve) : c.trace = range c.rep := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe c ⟨t, ht⟩).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, N17_2Chart.run_coe c u⟩

theorem trace_ofRaw (p : RawCurve) : (Curve.ofRaw p).trace = range p := by
  have hq : Curve.ofRaw (Curve.ofRaw p).rep = Curve.ofRaw p := N17_2Chart.ofRaw_rep _
  have h0 : matchCost (Curve.ofRaw p).rep p = 0 :=
    matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact hq)
  rw [trace_eq_range]
  exact Subset.antisymm (range_subset_of_matchCost h0)
    (range_subset_of_matchCost (by rw [matchCost_comm]; exact h0))

theorem firstTime_bdd (c : Curve) (A : Set Sph) :
    BddBelow (insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ A}) :=
  ⟨0, by
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.1⟩

theorem firstTime_mem (c : Curve) (A : Set Sph) : c.firstTime A ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le (firstTime_bdd c A) (mem_insert 1 _)⟩
  rintro x (rfl | hx)
  · exact zero_le_one
  · exact hx.1.1

theorem firstTime_le {c : Curve} {A : Set Sph} {t : ℝ} (ht : t ∈ unitInterval)
    (hA : c.run t ∈ A) : c.firstTime A ≤ t :=
  csInf_le (firstTime_bdd c A) (mem_insert_of_mem 1 ⟨ht, hA⟩)

theorem trace_through_subset (c : Curve) (A : Set Sph) :
    (c.through A).trace ⊆ c.run '' Icc 0 (c.firstTime A) := by
  obtain ⟨hT0, hT1⟩ := firstTime_mem c A
  rw [through_eq, trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  have hu0 : (0 : ℝ) ≤ c.firstTime A * u := mul_nonneg hT0 u.2.1
  have hu1 : c.firstTime A * u ≤ c.firstTime A := mul_le_of_le_one_right hT0 u.2.2
  have hmem : c.firstTime A * u ∈ Icc (0 : ℝ) 1 := ⟨hu0, hu1.trans hT1⟩
  refine ⟨c.firstTime A * u, ⟨hu0, hu1⟩, ?_⟩
  show c.run (c.firstTime A * u) = c.rep (projIcc 0 1 zero_le_one (c.firstTime A * u))
  rw [N17_2Window.run_eq]

end IGBlueprint.Lib.N15_3G1Cut
