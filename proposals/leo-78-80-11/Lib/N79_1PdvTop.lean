import IGBlueprint.Lib.N79_1PdvAsm
import IGBlueprint.Lib.N79_1PdvCht
import IGBlueprint.Lib.N79_1PdvLaw
import IGBlueprint.Lib.N79_1PdvRun
import IGBlueprint.Lib.N79_1PmtMrk
import IGBlueprint.Lib.N79_1PmtTrn
import IGBlueprint.Lib.N79_1PwmCod
import IGBlueprint.Lib.N79_1PwmMea

/-!
# Second line of node 79.1: `LateDoorAt true κ` for each small `κ > 0`

The seven pieces of `N79_1PdvStp`: the chart, the law and the run are in `N79_1Pdv*`, the marks and the turn in `N79_1Pmt*`, the measurability in `N79_1Pwm*`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Pdv

open IGBlueprint.Lib.N79_1Sty

/-- **`LateDoorAt true κ`** for each small `κ`. -/
theorem exists_lateDoorAt : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → LateDoorAt true κ := by
  obtain ⟨κ₁, h0, h⟩ := exists_doorRunT
  exact ⟨κ₁, h0, fun κ h1 h2 => lateDoorAt_of_parts doorChartT N79_1Pmt.doorMarksT N79_1Pmt.doorTurnT doorLawT (h κ h1 h2) N79_1Pwm.lateMeasT N79_1Pwm.wallCodeT⟩

/-- For some `κ > 0`. -/
theorem lateDoorAt_true : ∃ κ : ℝ, 0 < κ ∧ LateDoorAt true κ := by
  obtain ⟨κ, h0, h⟩ := exists_lateDoorAt
  exact ⟨κ, h0, h κ h0 le_rfl⟩

end IGBlueprint.Lib.N79_1Pdv
