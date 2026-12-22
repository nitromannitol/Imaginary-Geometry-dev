import IGBlueprint.Lib.N8_4FarPieces
import IGBlueprint.Lib.N8_4FarWalk
import IGBlueprint.Lib.N8_1_FireLaw
import IGBlueprint.Lib.N8_1_FiniteTravel
import IGBlueprint.Lib.N8_1_CursorMoves
import IGBlueprint.Lib.N42_1WordReads
import IGBlueprint.Lib.N6_3Fix

/-!
# Node 8.4: the far cursor after one firing

A far stage that follows the near stage up to its life fires the far cursor to the far cursor of
the fired near cursor, with the far mark at its new position.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_4

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric N7_3Base N7_3Geometry N8_2PassPrem
open IGBlueprint.Lib.N8_1StageAlign N8_2Up N8_2CodeCont N42_1RecordOperations

/-- Two generated stages of equal life with equal traces have the same raw curve. -/
theorem raw_congr {a b : Stage} (ha : a.generated) (hb : b.generated) (hη : a.η = b.η)
    (hl : a.life = b.life) : PathMeasurable.raw a = PathMeasurable.raw b := by
  have hga := PathMeasurable.good_of_generated ha
  have hgb := PathMeasurable.good_of_generated hb
  refine ContinuousMap.ext fun u => ?_
  rw [PathMeasurable.raw_apply, if_pos hga, PathMeasurable.raw_apply, if_pos hgb]
  unfold Stage.fromTime Stage.endPoint
  rw [hη, hl]

/-- What a far stage shares with the near stage it follows: everything the cursor reads. -/
structure Follows (w : Word) (b c : Stage) : Prop where
  life : c.life = b.life
  eta : c.η = b.η
  drive : c.W = b.W
  marks : ∀ s i, i < (w.atSide s).length → ∀ t, c.V s i t = b.V s i t

theorem follows_of_agree {k : ℝ} {w w' : Word} {R : ℝ} {b c : Stage}
    (hb : FireOK k .right w b) (hc : FireOK k .right w' c) (hfin : b.life ≠ ⊤)
    (hag : AgreeWithin w R b c) (hR : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ b.life → ‖b.η u‖ ≤ R)
    (hwb : ∀ s i, i < (w.atSide s).length → i < (w'.atSide s).length) :
    Follows w b c := by
  set T := b.life.toNNReal with hTdef
  have hT : (T : ℝ≥0∞) = b.life := ENNReal.coe_toNNReal hfin
  have hat : ∀ u : ℝ≥0, u ≤ T → (u : ℝ≥0∞) ≤ c.life ∧ c.η u = b.η u ∧ c.W u = b.W u ∧
      (∀ s i, i < (w.atSide s).length → c.V s i u = b.V s i u) ∧
      ((u : ℝ≥0∞) = b.life → c.life = b.life) := by
    intro u hu
    have hu' : (u : ℝ≥0∞) ≤ b.life := hT ▸ ENNReal.coe_le_coe.2 hu
    exact hag u hu' fun x hx => hR x ((ENNReal.coe_le_coe.2 hx).trans hu')
  have hlife : c.life = b.life := (hat T le_rfl).2.2.2.2 hT
  have hbf : b.toDrive.frozen w := hb.2.2.2.2.2.2.2.2
  have hcf : c.toDrive.frozen w' := hc.2.2.2.2.2.2.2.2
  have hge : ∀ u : ℝ≥0, T ≤ u → b.life ≤ (u : ℝ≥0∞) := fun u hu =>
    hT ▸ ENNReal.coe_le_coe.2 hu
  have hcT : c.life.toNNReal = T := by rw [hlife]
  have hbfr : ∀ u : ℝ≥0, T ≤ u → b.W u = b.W T ∧ ∀ s i, b.V s i u = b.V s i T :=
    fun u hu => hbf.2.2.2 u (hge u hu)
  have hcfr : ∀ u : ℝ≥0, T ≤ u → c.W u = c.W T ∧ ∀ s i, c.V s i u = c.V s i T := by
    intro u hu
    have h := hcf.2.2.2 u (show c.life ≤ (u : ℝ≥0∞) by rw [hlife]; exact hge u hu)
    rw [show c.toDrive.life.toNNReal = T from hcT] at h
    exact h
  refine ⟨hlife, funext fun u => ?_, funext fun u => ?_, fun s i hi u => ?_⟩
  · rcases le_total u T with hu | hu
    · exact (hat u hu).2.1
    · have h1 := hc.1.2.2.1 u (show c.life ≤ (u : ℝ≥0∞) by rw [hlife]; exact hge u hu)
      have h2 := hb.1.2.2.1 u (hge u hu)
      rw [h1, h2, hcT]
      exact (hat T le_rfl).2.1
  · rcases le_total u T with hu | hu
    · exact (hat u hu).2.2.1
    · rw [(hcfr u hu).1, (hbfr u hu).1]
      exact (hat T le_rfl).2.2.1
  · rcases le_total u T with hu | hu
    · exact (hat u hu).2.2.2.1 s i hi
    · rw [(hcfr u hu).2, (hbfr u hu).2]
      exact (hat T le_rfl).2.2.2.1 s i hi

/-- A far stage that follows the near stage gives the far cursor of the near step. -/
theorem afterFire_farCur {k : ℝ} {p : CodedCursor} {L : ℝ} {b c : Stage}
    (hb : FireOK k .right p.2.1 b)
    (hc : FireOK k .right (farRight p.2.1 L (farWeight p.2.1)) c)
    (hfin : b.life ≠ ⊤) (h : Follows p.2.1 b c) :
    afterFire (farCur L p) c =
      farCur (c.V .right p.2.1.right.length b.life.toNNReal - c.W b.life.toNNReal)
        (afterFire p b) := by
  set T := b.life.toNNReal with hTdef
  have hbf : b.toDrive.frozen p.2.1 := hb.2.2.2.2.2.2.2.2
  have hcf := hc.2.2.2.2.2.2.2.2
  have hcfin : c.life ≠ ⊤ := by rw [h.life]; exact hfin
  have hraw : PathMeasurable.raw c = PathMeasurable.raw b := raw_congr hc.1 hb.1 h.eta h.life
  have hchart : N42_1StageChartCode.chartCode c T = N42_1StageChartCode.chartCode b T := by
    unfold N42_1StageChartCode.chartCode N42_1StageChartCode.driver
    rw [h.drive]
  have hword : c.reword p.2.1 T = b.reword p.2.1 T := by
    have hl : ∀ i : Fin p.2.1.left.length, c.toDrive.left p.2.1 i T =
        b.toDrive.left p.2.1 i T := fun i => h.marks .left i i.2 T
    have hr : ∀ i : Fin p.2.1.right.length, c.toDrive.right p.2.1 i T =
        b.toDrive.right p.2.1 i T := fun i => h.marks .right i i.2 T
    unfold Stage.reword
    simp only [hl, hr, h.drive]
  have hrew : N42_1WordReads.rewordC c (farRight p.2.1 L (farWeight p.2.1)) T =
      farRight (N42_1WordReads.rewordC b p.2.1 T)
        (c.V .right p.2.1.right.length T - c.W T) (farWeight p.2.1) := by
    rw [N42_1WordReads.rewordC_eq hcf, N42_1WordReads.rewordC_eq hbf, reword_farRight, hword]
  have hweight : farWeight (b.reword p.2.1 T) = farWeight p.2.1 := by
    unfold farWeight
    rw [N6_3.total_reword]
  have hcT : c.life.toNNReal = T := by rw [h.life]
  unfold afterFire farCur
  simp only [hfin, hcfin, if_false, hcT, hraw, hchart, hrew]
  rw [show N42_1WordReads.rewordC b p.2.1 T = b.reword p.2.1 T from
    N42_1WordReads.rewordC_eq hbf T, hweight, ← hTdef]

end IGBlueprint.Lib.N8_4
