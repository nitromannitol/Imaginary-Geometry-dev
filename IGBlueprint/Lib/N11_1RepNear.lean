import IGBlueprint.Lib.N11_1RepNearVan

/-! # Node 11.1: matching banks near the gates give close laws in the gates

`near : Near`. The difference of the means is small in the gates (`near_van`), the traces are small
(`exists_local`), and `exists_af` turns both into the affinity. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open IGBlueprint.Lib.N11_1FinAff (af)
open IGBlueprint.Lib.N11_1FinCov (box box_mono cells mem_cells cells_mono Gated exists_local exists_uniform)
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs

namespace IGBlueprint.Lib.N11_1RepNear

open IGBlueprint IGBlueprint.Lib.N11_1Rep

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k : ℝ} {e e' : Curve} {K K' : Measure HField} {m m' : ℂ → ℝ}

theorem af_final {x ε : ℝ} (hx : x ≤ 8 * ε) : 1 - ε ≤ Real.exp (-x / 8) := by
  have := Real.add_one_le_exp (-x / 8)
  linarith

end IGBlueprint.Lib.N11_1RepNear

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint.Lib.N11_1RepNear

end IGBlueprint.Lib.N11_1Rep
