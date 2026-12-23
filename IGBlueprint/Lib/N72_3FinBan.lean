import IGBlueprint.Lib.N72_3FinTop

/-!
# Node 72.3: `BandStep` from a statement on one path

`LapStep` (open, deterministic): a path with its marks which closes at the increasing collision, and the band of its lift. Then the current domain lifts to a
domain `E` over the half-plane, and the band lies along `E` exactly on the first piece of its right wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib

/-- **The lap** (deterministic). -/
def LapStep : Prop := ∀ (p : ConeProfile) (r : Radial) (W : BankPair), Good p r → W.encloses (old p r) →
  ∃ E R, Old r (T p r) E W (old p r) R

/-- **`BandStep` from `LapStep`.** -/
theorem bandStep_of (h72 : Used72_2) (h : LapStep) : BandStep := by
  intro _ hd p hp
  filter_upwards [ae_good h72 hp, hd p hp] with r h1 h2 hf
  obtain ⟨W, hW⟩ := (h1 hf).exists_band h2
  obtain ⟨E, R, h3⟩ := h p r W (h1 hf) hW
  exact ⟨E, W, _, R, h3⟩

end IGBlueprint.Lib.N72_3Fin
