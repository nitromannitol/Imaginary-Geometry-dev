import IGBlueprint.Lib.PrintedP5Law
import IGBlueprint.Lib.PrintedP8fLaw

/-!
# IG IV, Theorem 1.7: the premise of the statement for two interior lines

`PairLawStmt` is the premise of `interior_law_domain`. It is the type of `printed_flowLines_pair`.
-/

set_option autoImplicit false

namespace IGBlueprint.PrintedIV

/-- The premise of `interior_law_domain` holds. -/
theorem pairLawStmt_holds : PairLawStmt := by
  intro b p u₁ u₂ v₁ v₂ hp hk hb h₀ hu₁ hu₂ μ hμ
  exact printed_flowLines_pair b p u₁ u₂ v₁ v₂ hp hk hb h₀ hu₁ hu₂ μ hμ

end IGBlueprint.PrintedIV
