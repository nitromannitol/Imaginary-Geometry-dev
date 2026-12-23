import IGBlueprint.Lib.N14_1FinTrcFwdUpp
import IGBlueprint.Lib.N14_1FinTrcFwdLwd
import IGBlueprint.Lib.N14_1FinTrcRomLft

/-!
# The comparison of two inward chords

* `endR : EndR k`, so `endIn : EndIn k`: the right chord, with room for the second curve.
* `endB : EndB k`: the left chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint IGBlueprint.Lib.N14_1FinTrc

variable {k : ℝ}

/-- **The comparison of two right chords, read from `∞` to `0`.** -/
theorem endR (hk : ordinary k) : EndR k := fun L B r hB hr =>
  uni_mul (uppR hk L B r hB hr) (lowR hk L B r hB hr) fun a _ _ _ _ _ _ _ h0 h1 _ h2 h3 => cmpIn_of_parts (evE (rayT_ok a h0 h1)) h2 h3

theorem endIn (hk : ordinary k) : EndIn k := endIn_of (endR hk)

/-- **The comparison of two left chords, read from `∞` to `0`.** -/
theorem endB (hk : ordinary k) : EndB k := fun L B r hB hr =>
  uni_mul (uppB hk L B r hB hr) (lowL_of hk N14_1FinTrcRom.roomVLS L B r hB hr) fun _ _ _ _ _ _ _ _ _ _ hf h2 h3 => cmpIn_of_parts (evE (lftT_ok hf)) h2 h3

end IGBlueprint.Lib.N14_1FinTrcFwd
