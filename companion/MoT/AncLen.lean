import MoT.SrfCut

/-! # The length of the beads before a bead (used in the statements of Sections 4 and 16) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.Anc

/-- Total length on the bank `s` of all beads before the bead `m`, "the sum of the lengths on that bank of all preceding beads": the position
at which the bead `m` begins; in Section 16 the text's `X_{s-}`, `Y_{s-}`. -/
def prefixLen (γ : ℝ) (r : RawChain HField) (s : Side) (m : ℕ) : ℝ≥0∞ :=
  ∑' j, if (r j).isSome ∧ lab r j < lab r m then bankTotal γ (fieldAt r j) s else 0

end MoT.Anc
