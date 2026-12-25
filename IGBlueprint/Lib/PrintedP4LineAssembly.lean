import IGBlueprint.Lib.PrintedP4LineOnly
import IGBlueprint.Lib.PrintedP4LineContact

/-!
# The last sentence of Theorem 1.8 for lines from the real line

Existence, uniqueness and the statement at the contact together, under gaps below `π`.
-/

set_option autoImplicit false

namespace IGBlueprint.PrintedIV.P18

/-- **The last sentence of Theorem 1.8** for every line from the real line, under gaps below `π`. -/
theorem lastSentenceLineNarrow : LastSentenceLineNarrow :=
  lastSentenceLineFor_of_pieces lineGoesOn_narrow lineOnly_narrow lineToContact

end IGBlueprint.PrintedIV.P18
