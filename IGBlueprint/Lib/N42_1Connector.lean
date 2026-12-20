import IGBlueprint.Walk
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N42_1Translation

/-! Translation across a deterministic real connector changes the actual
conditional field to the new rooted word, retaining its boundary data. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1Connector

/-- `Word.breaks` and the established finite mark set are identical. -/
theorem breaks_eq_marksF (w : Word) : w.breaks = N7_1H.marksF w := by
  ext x
  simp [Word.breaks,N7_1H.marksF,List.map_append]

/-- The boundary steps of the word select exactly its original bounded
harmonic extension and its field law. -/
theorem stepsOf_law (k : ℝ) (w : Word) : (N7_1H.stepsOf k w).law = w.field k := by
  unfold N7_1H.stepsOf Steps.law Steps.mean Word.field Word.mean
  rw [N7_1H.coe_marksF]

/-- The recentered field at a boundary advance has precisely the field
law of `Word.atNewRoot` used by the frozen walk. -/
theorem atNewRoot_field {k : ℝ} (hk : 0 < k) (w : Word) (x : ℝ) :
    (w.field k).map (pullAdd hWin (fun z => z+x) (fun _ => 0)) =
      (w.atNewRoot k x).field k := by
  have he : pullAdd hWin (fun z : ℂ => z+x) (fun _ => 0) =
      InteractingSLE.Exist.flowField x 0 :=
    funext fun h => N42_1Translation.pullAdd_translate x 0 h
  rw [he,←stepsOf_law k w]
  have h := N42_1WordField.word_flow_field_law (N7_1H.stepsOf_valid k w) hk x 0
  rw [zero_mul] at h
  exact h.trans (by rw [Word.atNewRoot,breaks_eq_marksF]; rfl)

end IGBlueprint.Lib.N42_1Connector
