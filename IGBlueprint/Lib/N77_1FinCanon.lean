import IGBlueprint.Lib.N77_1FinPair
import IGBlueprint.Lib.N74_0FinMar

/-!
# Two facts about the canonical pair, for node 77.0

* `resample`: each canonical pair has the two conditional laws of the ordered resampling (corrected component law).
* `fst_law`, `snd_law`: both curves have the one-curve law of drift `-β/√q`.

No open inputs. The file imports neither 77.0 nor the final files of 77.1 and 74.0.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib.N77_2Fin

theorem resample (p : PairParameters) (hp : p.good) (β : ℝ) : OrderedResampling' p (canonicalPair p β) := pairStep p hp β

theorem fst_law (p : PairParameters) (hp : p.good) (β : ℝ) :
    (canonicalPair p β).map Prod.fst = wpTrace p.q p.ρ (-β / Real.sqrt p.q) := (N74_0Fin.marginalStep p hp β).1

theorem snd_law (p : PairParameters) (hp : p.good) (β : ℝ) :
    (canonicalPair p β).map Prod.snd = wpTrace p.q p.ρ (-β / Real.sqrt p.q) := (N74_0Fin.marginalStep p hp β).2

end IGBlueprint.Lib.N77_1Fin
