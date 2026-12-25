import IGBlueprint.S76QuantumData
import Mathlib
import MoT.SrfChain

/-!
# Words for the chain cut at a label (4.C2g): the part up to `T`, the part after `T` with labels counted from `T`, and one chain put after another
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint
open scoped Classical

namespace MoT.Sk04

/-- The entries with label at most `T`. -/
def upTo {X : Type} (T : ℝ) (r : RawChain X) : RawChain X := fun n => (r n).bind fun p => if p.1 ≤ T then some p else none

/-- The entries with label larger than `T`; the labels are counted from `T`. -/
def after {X : Type} (T : ℝ) (r : RawChain X) : RawChain X := fun n => (r n).bind fun p => if T < p.1 then some (p.1 - T, p.2) else none

/-- The entries of `r` up to `T`, then all of `s`, its labels moved up by `T` (even places: `r`; odd places: `s`). -/
def putAfter {X : Type} (T : ℝ) (r s : RawChain X) : RawChain X :=
  fun n => if n % 2 = 0 then upTo T r (n / 2) else (s (n / 2)).map fun p => (p.1 + T, p.2)

end MoT.Sk04
