import IGBlueprint.Lib.N11_4WlkJoin
import IGBlueprint.Lib.N11_4RdgJoin
import IGBlueprint.Lib.N11_3RmuFree

/-!
# Node 11.4: the departure at all three shapes

`departureLocalStmtU`, `departureStmtU`: `DepartureLocalStmtU` and `DepartureStmtU` (`N11_3RmuFree`, the statements of
`S2_N11_4Frames` with the repaired rear clause `beyondU`), without hypotheses.
-/

set_option autoImplicit false

open Set

namespace IGBlueprint.Lib.N11_4Wlk

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_3Rmu
  IGBlueprint.Lib.N14_1FinTrcRom

/-- At the shapes `redraw` and `walk` the clause on the rear is empty. -/
theorem local_ne_free {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) (hne : κ ≠ .free) {r : Side → ℝ} {N₀ : ℕ}
    {B₀ : ℝ} (h : DesignAt J κ r N₀ B₀) : LocalStmtAtR beyondU J κ r N₀ B₀ := by
  obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, hm, hx⟩ := local_of_design hJ hκ h
  refine ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, hm, fun x ok => ?_⟩
  obtain ⟨A, h1, h2, h3, h4, -, h6⟩ := hx x ok
  exact ⟨A, h1, h2, h3, h4, fun e => absurd e hne, h6⟩

/-- **The departure at every shape, with local data.** -/
theorem departureLocalStmtU : DepartureLocalStmtU := by
  intro J hJ κ hκ hU r hr N₀ B₀
  cases κ with
  | redraw => exact local_ne_free hJ hκ (by simp) (N11_4Rdg.redrawDesign J hJ hU r hr N₀ B₀)
  | walk s => exact local_ne_free hJ hκ (by simp) (walkDesign J hJ s hκ hU r hr N₀ B₀)
  | free => exact departureLocalStmtU_free J hJ hU r hr N₀ B₀

/-- **The departure at every shape.** -/
theorem departureStmtU : DepartureStmtU := departureU_of_local departureLocalStmtU

end IGBlueprint.Lib.N11_4Wlk
