import IGBlueprint.Lib.N78_MotRoot
import IGBlueprint.Lib.N78_MocMea

/-!
# Node 78.1: **`ContThinStep`** from `SeedThinStep` alone

The measurability of the continuation is `N78_Moc.aem_contLine`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N78_Mot

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N78_Mco (ThinIn SeedThinStep)

/-- **The continuation of a seed line is thin**, for every legal word. -/
theorem ae_contLine_thin (hS : SeedThinStep) {q : ℝ} (hq : flowing q) {w : Word} (hw : w.legal) {z : ℂ} (hz : z ∈ H) :
    ∀ᵐ h ∂w.field q, ThinIn (contLine q w z h).finiteTrace := by
  have hP := N78_Moc.prob_word q w
  refine N43_5Fin.ae_of_fib (d := cod q w z) ((aem_contLine hq hw hz).nullMeasurable measurable_thin) ?_
  filter_upwards [fibres hq hz, hS q hq w z hz 0, stem_seed hq hz] with h₀ F h1 h2
  exact fibre_thin hq hw F (by rw [h2]; exact h1)

/-- **`ContThinStep`**, from the thinness of the seed lines. -/
theorem contThinStep (hS : SeedThinStep) : ContThinStep := fun _ hp j _ hz => ae_contLine_thin hS hp.1 (moving_legal hp j) hz

end IGBlueprint.Lib.N78_Mot
