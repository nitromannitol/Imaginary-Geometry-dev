import IGBlueprint.Lib.N42_1FieldUpdate
import IGBlueprint.Lib.N42_1ConnectorLaw
import IGBlueprint.Lib.N42_1UpdateExact
import IGBlueprint.Lib.N42_1EventRead
import IGBlueprint.Lib.N21_2Anchor
import InteractingSLE.Spec.Exist.StagedLaw3Trans

/-! The finite updated field uses the old unshifted sample; adding the
new angle before the launch or after its chart read gives the same
distribution. The deterministic connector has precisely the next word law. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1AdvanceField

open N42_1OutwardCode N42_1RecordUpdate N42_1EventRead
open InteractingSLE InteractingSLE.Exist.StagedLaw LQGMetric

theorem recField_shift (k c : ℝ) (r : RecData) (g : HField) :
    recField k r (shift g c)=shift (recField k r g) c := by
  apply DFunLike.ext
  intro φ
  rw [N21_2.shift_apply_window]
  have h1 := IsChartTransport.apply_eq (isConformal_recChart r)
    (isChartTransport_recField k r (shift g c)) φ
  have h2 := IsChartTransport.apply_eq (isConformal_recChart r)
    (isChartTransport_recField k r g) φ
  rw [h1,h2,N21_2.shift_apply_window]
  unfold mass
  rw [Chart.integral_pushTest]
  ring

theorem field_shift_finite (k c : ℝ) (p : Input) (g : HField) (hfin : duration p≠⊤) :
    N42_1FieldUpdate.field k (p,shift g c) =
      shift (N42_1FieldUpdate.field k (p,g)) c := by
  unfold N42_1FieldUpdate.field
  rw [if_neg hfin,if_neg hfin]
  split_ifs
  · exact recField_shift k c _ g
  · rw [←N42_1Translation.pullAdd_translate,←N42_1Translation.pullAdd_translate]
    exact (N42_1ConnectorLaw.shift_translate _ _ _).symm

theorem turned_shift_eq (k : ℝ) (i : BoundaryTurn) (r : RecordCode) (g : HField) :
    shift (shift g (-r.2.2.1*chi k)) (i.θ*chi k) =
      shift g ((i.θ-r.2.2.1)*chi k) := by
  rw [N21_2.shift_shift_window]
  congr 1
  ring

theorem turned_field_map {k : ℝ} (hk : 0<k) (i : BoundaryTurn) (r : RecordCode) :
    ((previous r).2.1.field k).map (fun g=>shift g ((i.θ-r.2.2.1)*chi k)) =
      (turnWord k i r).field k :=
  (N42_1TurnField.field_turn hk (previous r).2.1 r.2.2.1 i.θ).symm

/-- The finite real advance is deterministic given the prior record,
even when the continuation threshold holds the same instruction. -/
theorem walk_fiber_map {k : ℝ} (hk : 0<k) (i : BoundaryTurn) (r : RecordCode)
    (ho : (turnWord k i r).ordered) (hfin : duration (r,walkEvent k i r)≠⊤) :
    let p : Input := (r,walkEvent k i r)
    ((previous r).2.1.field k).map
      (fun g=>shift (N42_1FieldUpdate.field k (p,shift g (-r.2.2.1*chi k))) (i.θ*chi k)) =
      (nextWord k p).field k := by
  let p : Input := (r,walkEvent k i r)
  have hkind : p.2.2.1.1=false := rfl
  have ht : turn k p=turnWord k i r := rfl
  have hnext : nextWord k p=(turnWord k i r).atNewRoot k (distance p) := by
    unfold nextWord
    rw [if_neg hfin,hkind,if_neg Bool.false_ne_true,ht,N42_1UpdateExact.root_eq ho]
  change ((previous r).2.1.field k).map
    (fun g=>shift (N42_1FieldUpdate.field k (p,shift g (-r.2.2.1*chi k))) (i.θ*chi k)) =
      (nextWord k p).field k
  rw [hnext]
  have hF (g : HField) : N42_1FieldUpdate.field k (p,g) =
      pullAdd hWin (fun z=>z+distance p) (fun _=>0) g := by
    unfold N42_1FieldUpdate.field
    rw [if_neg hfin,hkind,if_neg Bool.false_ne_true,N42_1Translation.pullAdd_translate]
  simp only [hF]
  exact N42_1ConnectorLaw.connector_field_law hk (previous r).2.1 r.2.2.1 i.θ (distance p)

end IGBlueprint.Lib.N42_1AdvanceField

#print axioms IGBlueprint.Lib.N42_1AdvanceField.recField_shift
#print axioms IGBlueprint.Lib.N42_1AdvanceField.field_shift_finite
#print axioms IGBlueprint.Lib.N42_1AdvanceField.turned_shift_eq
#print axioms IGBlueprint.Lib.N42_1AdvanceField.turned_field_map
#print axioms IGBlueprint.Lib.N42_1AdvanceField.walk_fiber_map
