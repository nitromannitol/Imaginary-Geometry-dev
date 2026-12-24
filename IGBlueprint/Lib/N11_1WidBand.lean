import IGBlueprint.Lib.N11_1FinBand
import IGBlueprint.Lib.N11_1WidTop
import IGBlueprint.Lib.N11_1WidLoc

/-! # Node 11.1 for wider gates: two charts of one gate in a band -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open InnerProductSpace
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)
open IGBlueprint.Lib.N11_1FinMax (band_max)
open QuantumZipper (H)

namespace IGBlueprint.Lib.Wid.N11_1FinRail

open IGBlueprint.Lib.N11_1FinRail

variable [Tall]

variable {D D' : Set ℂ} {N N' F P P' : ℂ → ℂ}

/-- The gate read in the chart. -/
structure Gt (D : Set ℂ) (N F P : ℂ → ℂ) : Prop where
  ch : Cht D N
  maps : MapsTo F (box J 0 Hh) D
  Fd : DifferentiableOn ℂ F (box J 0 Hh)
  eq : ∀ z ∈ box J 0 Hh, P z = N (F z)
  rail : Rail P

end IGBlueprint.Lib.Wid.N11_1FinRail
