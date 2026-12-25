import MoT.S13C1

/-!
# 15.J1: every component of the complement of a chord is a piece of exactly one side (`21-thin.tex` 223 to 246)

The deterministic form of `S13C1.walls_geometry` (2). The, word for word.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint

namespace MoT.S15B3

/-- **15.J1: every component is a piece of exactly one side.** Let the chord `c` have the geometry of 12.G. Each component of its complement in the
half-plane is a piece of the sector on exactly one side of `c`. Deterministic, one bead. -/
theorem comp_one_side {k : ℝ} {ws : Side → ℝ} {c : Curve} (hc : S12G.ChordGeom k ws c) {U : Region} (hU : IsComp (half \ c.trace) U) :
    ∃! s : Side, ∃ p : Piece, IsPiece half (walls (sideOf s) fun _ : Fin 1 => c) p ∧ p.U = U :=
  S13C1.comp_side ⟨hc.simple, hc.chord⟩ hU

end MoT.S15B3
