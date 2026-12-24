import IGBlueprint.Lib.N77_5FinFstPts
import IGBlueprint.Lib.N77_1FinMixCod
import IGBlueprint.Lib.N77_5RayOuter
import IGBlueprint.Lib.N64_3FinMea
import IGBlueprint.Lib.N5_3MarkedPasted

/-!
# Node 77.5, support of the first path: the order of the swapped pair, and `Keep` as a projection of a Borel set
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_1Fin IGBlueprint.Lib.N77_2Fin

/-- **The first path lies between the second one and its next translate.** -/
theorem ord_swap {X Y : Curve} (h : Ordered (X,Y)) : Ordered (Y,X) := by
  obtain ⟨a,b,h⟩ := (ordered_iff _).1 h
  have hc := core_of_ordered h
  refine (ordered_iff _).2 ⟨b,a.translate 1,ordered_of_core h.2.1 (trans_lifts h.1 1)
    ⟨hc.lg,proper_deck hc.lf 1,hc.hi,below_trans hc.lf hc.lg hc.lo 1,hc.n2,fun s t hst => ?_⟩⟩
  exact fun h' => hc.n1 s t hst ((sub_trans 1).1 h')

/-- The held lift of the second path and the relative lift of the first one. -/
theorem ord_lifts {X Y : Curve} (h : Ordered (X,Y)) : orderedLifts (heldLift Y) (relativeLift (heldLift Y) X) (Y,X) :=
  held_core (ord_swap h)

theorem measurable_outS : Measurable outS := by
  unfold outS
  exact IGBlueprint.Lib.N77_5RayMeas.continuous_invertedReverse.measurable.comp (measurable_fst.comp measurable_snd)

/-- `Keep` is the projection of a Borel set. -/
theorem ana_keep : Ana fun u : (Data × Curve) × Curve => Keep u.1.1 u.2 u.1.2 := by
  have o := measurable_outS
  have r : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have m1 : MeasurableSet {u : (Data × Curve) × Curve | u.1.1.1.Prefix u.2} :=
    N64_3Fin.measurableSet_prefix.preimage (f := fun u : (Data × Curve) × Curve => (u.1.1.1,u.2)) (by fun_prop)
  have m2 : MeasurableSet {u : (Data × Curve) × Curve | (outS u.1.1).rev.Prefix u.2.rev} :=
    N64_3Fin.measurableSet_prefix.preimage (f := fun u : (Data × Curve) × Curve => ((outS u.1.1).rev,u.2.rev)) (by fun_prop)
  have m3 : MeasurableSet {u : (Data × Curve) × Curve | u.1.1.1.finish ∈ u.1.2.trace} := by
    have := N1_1.measurable_finish
    exact N5_3.measurable_tracePoint.preimage (f := fun u : (Data × Curve) × Curve => (u.1.2,u.1.1.1.finish)) (by fun_prop)
  have m4 : MeasurableSet {u : (Data × Curve) × Curve | (outS u.1.1).start ∈ u.1.2.trace} := by
    have := N1_1.measurable_start
    exact N5_3.measurable_tracePoint.preimage (f := fun u : (Data × Curve) × Curve => (u.1.2,(outS u.1.1).start)) (by fun_prop)
  exact (Ana.of_meas (measurableSet_setOfPred.1 m1)).and ((Ana.of_meas (measurableSet_setOfPred.1 m2)).and
    ((Ana.of_meas (measurableSet_setOfPred.1 m3.compl)).and ((Ana.of_meas (measurableSet_setOfPred.1 m4.compl)).and
      (ana_ordered.comp (f := fun u : (Data × Curve) × Curve => (u.2,u.1.2)) (by fun_prop)))))

end IGBlueprint.Lib.N77_5FinFst
