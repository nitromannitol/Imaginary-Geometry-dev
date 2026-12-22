import IGBlueprint.Lib.N8_1_WallCoords
import IGBlueprint.Lib.N8_1_FullChart
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_3Pocket

/-! 8.1/128: moving walls stay moving inside a middle curve -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem MiddleMoving (s : Side) {u : Wall} {v : ℕ → Wall} (hw : WallMoving u v)
    {C : Curve} (hc : Middle C) :
    let p := incident C s.sign
    ContinuousOn p.chart (closure half) ∧ WallMoving (u.inSide p) (fun n => (v n).inSide p) := by
  intro p
  have hdisj : Disjoint C.trace s.physicalRay := by
    rw [Set.disjoint_left]
    rintro z hz ⟨x, hxr, rfl⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hxr
    obtain ⟨t, ht, htz⟩ := hz
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have h1 : pt 0 = realPt x := hc.1.1.symm.trans htz
      exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective h1)).symm
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · have h1 : pole = realPt x := hc.1.2.1.symm.trans htz
        exact OnePoint.coe_ne_infty _ h1.symm
      · have hhalf : realPt x ∈ half := htz ▸ hc.2.2 ⟨t, ⟨ht0, ht1⟩, rfl⟩
        obtain ⟨w, hw', hwx⟩ := hhalf
        have hw'' : w = (x : ℂ) := OnePoint.coe_injective hwx
        have h0 : 0 < w.im := hw'
        rw [hw'', Complex.ofReal_im] at h0
        exact absurd h0 (lt_irrefl _)
  have hfree : Free8 s.opp C := ⟨hc.2.1, hc.1, by cases s <;> exact hdisj⟩
  have hcont : ContinuousOn p.chart (closure half) := by
    have h := (FullChart hfree).1
    cases s <;> exact h
  have hside : p.side = s := (N7_3Pocket.full_ray_pocket hc.2.1 hc.1 hdisj).2.1
  obtain ⟨-, -, hder⟩ := N7_3Pocket.full_ray_realInv_props hc.2.1 hc.1 hdisj
  have hlen := fun n => ((WallCoords hw).1 n).1
  refine ⟨hcont, N7_3.valid_inSide_of_middle hw.1 hc, fun n => ⟨N7_3.valid_inSide_of_middle
    (hw.2.1 n).1 hc, (hw.2.1 n).2.1, ?_⟩, fun i => ?_⟩
  · simp only [Wall.inSide, List.map_map]
    exact (hw.2.1 n).2.2
  · by_cases hi : i < u.steps.length
    · have hx : 0 < (u.steps.getD i (0,0)).1 := by
        rw [List.getD_eq_getElem _ _ hi]; exact hw.1.2 ⟨i, hi⟩
      obtain ⟨d, -, hd⟩ := hder _ hx
      have h := (hd.continuousAt.tendsto.comp ((hw.2.2 i).const_mul s.sign)).abs
      have e : ∀ w : Wall, i < w.steps.length → ((w.inSide p).steps.getD i (0,0)).1
          = |p.realInv (s.sign * (w.steps.getD i (0,0)).1)| := by
        intro w hw'
        simp only [Wall.inSide, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hw', Option.map_some, Option.getD_some, hside]
      rw [e u hi]
      exact h.congr fun n => (e (v n) (by rw [hlen n]; exact hi)).symm
    · have e : ∀ w : Wall, w.steps.length = u.steps.length →
          ((w.inSide p).steps.getD i (0,0)).1 = 0 := by
        intro w hw'
        rw [List.getD_eq_default _ _ (show (w.inSide p).steps.length ≤ i by
          simp [Wall.inSide, hw']; omega)]
      rw [e u rfl]
      exact tendsto_const_nhds.congr fun n => (e (v n) (hlen n)).symm

end IGBlueprint.Lib.N8_1StageAlign
