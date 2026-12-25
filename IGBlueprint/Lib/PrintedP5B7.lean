import IGBlueprint.Lib.PrintedP5B7Defs
import IGBlueprint.Lib.PrintedP5B7c

/-!
# IG IV, Theorem 1.7, part B: the records when one line is whole

Line 2 is taken whole and line 1 up to the size `q`. `wholeRecord` is what is known, `wholeDomain` the domain off the two
lines. The law of every test given this record is `nor_whole` in `PrintedP5NorWhole`.

**Heights.** A line can end before a fixed size, and no integer is attached to a size which is not reached. So each
height is read at the first size `1 / (j + 1)`, at most `q` for line 1 and at most one for line 2, which its line reaches.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- What is known: line 2 whole, line 1 up to the size `q`, and the heights which are seen. -/
def wholeRecord (b : Background) (F₁ F₂ : Fld b.U → OffRay) (N₁ N₂ : ℝ → Fld b.U → ℤ) (q : ℝ) (f : Fld b.U) :
    (ℚ → Option Curve) × (ℚ → Option Curve) × ℤ × ℤ :=
  ((F₂ f).sample, offPast (F₁ f) q,
    seenHeights b (N₁ (refSize (F₁ f) q) f) (N₂ (refSize (F₂ f) 1) f))

/-- The domain off the whole of line 2 and off line 1 up to the size `q`. -/
def wholeDomain (b : Background) (F₁ F₂ : Fld b.U → OffRay) (q : ℝ) (f : Fld b.U) : Set ℂ :=
  points b.U \ (offWhole (F₂ f).sample ∪ offWhole (offPast (F₁ f) q))

end IGBlueprint.PrintedP5
