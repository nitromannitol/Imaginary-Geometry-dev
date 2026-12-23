import IGBlueprint.Lib.N42_3FinAsm
import IGBlueprint.Lib.N42_3FinDict
import IGBlueprint.Lib.N42_3FinChord
import IGBlueprint.Lib.N42_3FinCone
import IGBlueprint.Lib.N42_3FinSlt
import IGBlueprint.Lib.N42_3FinSml
import IGBlueprint.Lib.N47_2FinTipSch

/-!
# Node 42.3: exhaustion with the first angle fixed

The theorem has no hypotheses beyond those of the blueprint; node 42.2 is not used. The parts are `chord_step` (the chord is the
range of the counterflow), `cone_step` (light cone tips and exhaustion for a general word), `slit_step` (the chord before it meets the
first piece), `smallStep` (the first pieces are arbitrarily small), `all_step`, `first_step` (the dictionary of schedules) and
`extra_step` (the extra starts).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N42_3Fin

open IGBlueprint IGBlueprint.Lib

/-- **42.3. Exhaustion with the first angle fixed.** -/
theorem n42_3 (K : ℝ) (w : Word) (A : Set ℝ) (φ : ℝ) (D : ChordDictionary)
    (hK : 4 < K) (hw : w.legal) (ha : A.Countable) (hi : A ⊆ ordinaryAngles)
    (hc : ordinaryAngles ⊆ closure A) (hφ : φ ∈ A)
    (hr : ((w.outerSteps K).word (dual K) 0 φ).ready) (hv : D.valid A)
    (hd : ∀ᵐ h ∂(w.outerSteps K).law,
      D.dense (SwitchState.start (dual K) (w.outerSteps K) 0 h) (dual K) A) :
    (∀ᵐ h ∂(w.outerSteps K).law, firstExhaustion K w A φ D h) ∧
    extraStarts K w A φ D :=
  n42_3_of_steps chord_step (cone_step N47_2FinTip.schedStep) slit_step smallStep all_step first_step extra_step
    K w A φ D hK hw ha hi hc hφ hr hv hd

end IGBlueprint.Lib.N42_3Fin
