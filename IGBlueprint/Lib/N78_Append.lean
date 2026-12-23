import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N1_1LiftCut

/-! Node 78.1, the append identity (lem:annobserver). The path from the tip to its exit, followed by
the outer line after the exit point, is the full path after the tip. -/

noncomputable section

namespace IGBlueprint.Lib.N78_Append
open IGBlueprint IGBlueprint.Lib Set

/-- **The append identity.** `X` is the full path, `t₁` the time of the tip, `t₂` the time it leaves
the region, and after `t₂` it is the outer line `Y`. -/
theorem append_eq {X Y : Curve} (hL : 0 < N1_1.Lc X) {t₁ t₂ : ℝ} (h1 : t₁ ∈ unitInterval)
    (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ 1) (htail : X.part t₂ 1 = Y) :
    (X.part t₁ t₂).join Y = X.after (X.part 0 t₁) := by
  rw [N1_1.after_part X h1 hL, ← htail, N60_4Fin.join_adj X h12 h2]

end IGBlueprint.Lib.N78_Append
