import IGBlueprint.Lib.N72_7FinAcwMea
import IGBlueprint.Lib.N72_7FinAcwCln

/-!
# Node 72.7: `WordStep`

The word of the chord to `y` is measurable in the circle word (`wf_meas`), legal (`legal_far`) and `Clean` (`clean_far`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_7Fin.Acn

/-- **The word.** -/
theorem wordStep : WordStep := fun p hp _ y ρ e h0 h1 =>
  ⟨opb_meas e, wf_meas p.K y e, fun _ h => ⟨(legal_far hp.1.1 hp.2.2 h0 h).1, (legal_far hp.1.1 hp.2.2 h0 h).2, clean_far hp.1.1 h0 h1 h⟩⟩

end IGBlueprint.Lib.N72_7Fin.Acn
