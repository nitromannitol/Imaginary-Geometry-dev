import IGBlueprint.Lib.N78_MxuMrg
import IGBlueprint.Lib.N78_MxuSid
import IGBlueprint.Lib.N78_MxfTxt

/-!
# Node 78.1: `StopStep`

`head_once`: the clauses of `CutValuedOnce` for the head of a prefix stop, from `head_lines`, `head_sides`
and `head_merge`. `stopStep`: `N78_Mxf.StopStep`; a stop `none` is the stop at the time zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxu

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mco IGBlueprint.Lib.N78_Mse IGBlueprint.Lib.N78_Mvt
open IGBlueprint.Lib.N78_Mct (SetRec Loc setRec_trace)

attribute [-instance] IGBlueprint.curveTopology

/-- **The clauses for the head of a prefix stop**, with one continuation for all stops. -/
theorem head_once {p : PairParameters} (hp : p.good) (j σ : Bool) {zm zh : ℂ} (hm : zm ∈ H) (hh : zh ∈ H) :
    ∃ Cn : HField → Curve, Continued' p j σ zm zh Cn ∧ ∀ S : PrefixStop, S.Valid →
      ∃ g, Rec ((movingWord p j).field p.q) (headRec p j σ zm zh Cn S) (cutSet zm zh) g ∧
        ∀ᵐ h ∂(movingWord p j).field p.q, WallValues p.q (movingWord p j) (cutSet zm zh (headRec p j σ zm zh Cn S h)) (g (headRec p j σ zm zh Cn S h)) ∧
          OnceSides p.q (turn p j σ) zm zh (cutSet zm zh (headRec p j σ zm zh Cn S h)) (g (headRec p j σ zm zh Cn S h))
            (graphPath p.q (movingWord p j) h) (headRec p j σ zm zh Cn S h) := by
  have hq : flowing p.q := hp.1
  have hrd := N78_Mst.moving_ready p hp j
  obtain ⟨Cn, hone, hae⟩ := N78_Mwk.oneContinueStep' N78_Mcc.catchContStep p hp j zm hm
  have hCn : Measurable Cn := hone.1
  obtain ⟨hcon, hk⟩ := three_kern N78_Mth.seedThin N78_Mwk.joinReadStep hp j σ hm hh hone
  refine ⟨Cn, hcon, fun S hS => ?_⟩
  obtain ⟨g, R, hwall⟩ := head_rec j σ hS N78_Mwk.joinReadStep hCn hk hp hm hh
  refine ⟨g, R, ?_⟩
  have hpre : ∀ h, (headRec p j σ zm zh Cn S h).2.Prefix (graphPath p.q (movingWord p j) h) := fun h =>
    StrongMarkov.prefix_trans (through_prefix _ _) (head_prefix hS _)
  have v₄ := head_sides hq hrd (f := fun k : (Ray × Curve × Ray) × Curve => k.2) measurable_snd R (ae_of_all _ fun h => ⟨hpre h, subset_union_right⟩)
  filter_upwards [hwall, head_lines hp j σ hm hh hone hae R, v₄, head_merge hp j σ hm hh hCn hk hS R] with h a b c d
  exact ⟨a, all_of b.1 b.2.1 b.2.2 c d⟩

/-- The prefix stop of a stop; `none` stops at the time zero. -/
def ruleOf : N78_Mxf.Stop → PrefixStop
  | none => atStart
  | some S => S

/-- **`StopStep`.** -/
theorem stopStep : N78_Mxf.StopStep := by
  intro p hp j σ zm zh hm hh
  obtain ⟨Cn, hcon, hall⟩ := head_once hp j σ hm hh
  refine ⟨Cn, hcon, fun S hS => ?_⟩
  have hv : (ruleOf S).Valid := by
    cases S with
    | none => exact start_valid
    | some S => exact hS.1
  obtain ⟨g, R, hg⟩ := hall _ hv
  have hq := hp.1
  have hrd := N78_Mst.moving_ready p hp j
  -- the record of the text is this record
  have hte : ∀ᵐ h ∂(movingWord p j).field p.q, N78_Mxf.record p j σ zm zh Cn S h = headRec p j σ zm zh Cn (ruleOf S) h ∧
      N78_Mxf.recSet zm zh (N78_Mxf.record p j σ zm zh Cn S h) = cutSet zm zh (headRec p j σ zm zh Cn (ruleOf S) h) := by
    filter_upwards [seedCurve_eq (w := movingWord p j) (θ := 0) hq hm, seedCurve_eq (w := movingWord p j) (θ := turn p j σ) hq hh,
      three_line hp j σ hm hh Cn, N79_1PosSta.ae_graph hq hrd] with h a b c d
    have e1 : N78_Mxf.threeTrace zm zh (three p j σ zm zh Cn h) = triSet zm zh (three p j σ zm zh Cn h) := by
      show (seedCurve p.q (movingWord p j) zm 0 h).trace ∪ (Cn h).trace ∪ (seedCurve p.q (movingWord p j) zh (turn p j σ) h).trace = _
      rw [← a, ← b]; rfl
    have e2 : N78_Mxf.Stop.head S (graphPath p.q (movingWord p j) h) = headOf (ruleOf S) (graphPath p.q (movingWord p j) h) := by
      cases S with
      | none => exact (ite_eq_left (show (graphPath p.q (movingWord p j) h).start = pt 0 from d.2.1)).symm
      | some S => rfl
    have e3 : N78_Mxf.record p j σ zm zh Cn S h = headRec p j σ zm zh Cn (ruleOf S) h := by
      show (three p j σ zm zh Cn h, (N78_Mxf.Stop.head S (graphPath p.q (movingWord p j) h)).through (N78_Mxf.threeTrace zm zh (three p j σ zm zh Cn h))) = _
      rw [e1, e2]; rfl
    refine ⟨e3, ?_⟩
    rw [e3]
    show lineSet zm zh (three p j σ zm zh Cn h) ∪ _ = threeSet zm zh (three p j σ zm zh Cn h) ∪ _
    rw [c]
  refine ⟨g, ⟨?_, headRec p j σ zm zh Cn (ruleOf S), R.meas, hte.mono fun h a => a.1.symm, R.green.1, R.green.2.1, fun φ => (R.green.2.2 φ).trans ?_⟩, ?_⟩
  · filter_upwards [R.harm, hte] with h a b
    rw [b.2, b.1]
    exact a
  · filter_upwards [hte] with h b
    have b2 := b.2
    rw [b.1] at b2
    show _ = charGaussian _ (greenCov (H \ N78_Mxf.recSet zm zh (headRec p j σ zm zh Cn (ruleOf S) h)) φ φ)
    rw [b2]
  · filter_upwards [hg, hte] with h a b
    show WallValues p.q (movingWord p j) (N78_Mxf.recSet zm zh (N78_Mxf.record p j σ zm zh Cn S h)) (g (N78_Mxf.record p j σ zm zh Cn S h)) ∧
      OnceSides p.q (turn p j σ) zm zh (N78_Mxf.recSet zm zh (N78_Mxf.record p j σ zm zh Cn S h)) (g (N78_Mxf.record p j σ zm zh Cn S h))
        (graphPath p.q (movingWord p j) h) (N78_Mxf.record p j σ zm zh Cn S h)
    rw [b.2, b.1]
    exact a

end IGBlueprint.Lib.N78_Mxu
