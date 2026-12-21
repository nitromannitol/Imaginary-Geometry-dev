import IGBlueprint.Lib.N42_1Connector
import IGBlueprint.Lib.N42_1TurnField
import IGBlueprint.Lib.N21_2Anchor
import InteractingSLE.Spec.Jordan.Transport

/-! At a finite deterministic advance the active field law is exactly the
translated turned word, with the old angle shift removed from the field
before taking the literal next-step read. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory InteractingSLE
open scoped Classical

namespace IGBlueprint.Lib.N42_1ConnectorLaw

/-- Real translation and addition of a constant commute on the original
actual distribution. -/
theorem shift_translate (x a : ℝ) (g : HField) :
    shift (pullAdd hWin (fun z=>z+x) (fun _=>0) g) a =
      pullAdd hWin (fun z=>z+x) (fun _=>0) (shift g a) := by
  rw [N42_1Translation.pullAdd_translate,N42_1Translation.pullAdd_translate]
  apply ContinuousLinearMap.ext
  intro φ
  let ψ := Chart.pushTest (Exist.isConformal_shiftChart x) φ
  have hli : LocallyIntegrableOn (fun _ : ℂ=>a) (points hWin) := locallyIntegrableOn_const _
  change (Exist.flowField x 0 g) φ+regular hWin (fun _=>a) φ =
    Exist.flowField x 0 (shift g a) φ
  rw [Exist.flowField_apply,Exist.flowField_apply]
  simp only [zero_mul,add_zero]
  change g ψ+regular hWin (fun _=>a) φ=g ψ+regular hWin (fun _=>a) ψ
  rw [N25_2.regular_apply hli,N25_2.regular_apply hli,integral_const_mul,integral_const_mul]
  rw [Chart.integral_pushTest (Exist.isConformal_shiftChart x) φ]

/-- The literal new active field after moving a distance `x`, with the
prior shift removed and the new angle added, has exactly the re-rooted
word law on the same active marginal. -/
theorem connector_field_law {k : ℝ} (hk : 0<k) (w : Word) (old θ x : ℝ) :
    (w.field k).map (fun g=>shift (pullAdd hWin (fun z=>z+x) (fun _=>0)
      (shift g (-old*chi k))) (θ*chi k)) =
      ((w.more (-((θ-old)*chi k/lam k)) ((θ-old)*chi k/lam k)).atNewRoot k x).field k := by
  let T : HField→HField := pullAdd hWin (fun z=>z+x) (fun _=>0)
  let S : HField→HField := fun g=>shift g ((θ-old)*chi k)
  have he : (fun g : HField=>shift (T (shift g (-old*chi k))) (θ*chi k))=T∘S := by
    funext g
    unfold T S
    rw [N42_1ConnectorLaw.shift_translate,N21_2.shift_shift_window]
    congr 2
    ring
  have hT : Measurable T := by
    have he' : T=Exist.flowField x 0 := funext (N42_1Translation.pullAdd_translate x 0)
    rw [he']
    exact Exist.measurable_flowField x 0
  have hS : Measurable S := N25_2.measurable_add_fld _
  change (w.field k).map (fun g=>shift (T (shift g (-old*chi k))) (θ*chi k))=_
  rw [he,←Measure.map_map hT hS,←N42_1TurnField.field_turn hk w old θ]
  exact N42_1Connector.atNewRoot_field hk _ _

end IGBlueprint.Lib.N42_1ConnectorLaw

#print axioms IGBlueprint.Lib.N42_1ConnectorLaw.shift_translate
#print axioms IGBlueprint.Lib.N42_1ConnectorLaw.connector_field_law
