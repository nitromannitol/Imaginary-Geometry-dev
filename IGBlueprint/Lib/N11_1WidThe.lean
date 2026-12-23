import IGBlueprint.Lib.N11_1FinThe
import IGBlueprint.Lib.N11_1WidPole

/-! # Node 11.1 for wider gates: the difference of two maps with the same moved pole -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos koebeDistExp koebeDistExp_pos)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)
open scoped ComplexConjugate

namespace IGBlueprint.Lib.Wid.N11_1FinRail

open IGBlueprint.Lib.N11_1FinRail

variable [Tall]

variable {P P' : ℂ → ℂ}

theorem q_low : q ∈ tall := ⟨by simpa [q] using q_mem, by simp [q]⟩

theorem box_wide : box J 0 Hh ⊆ box J (-Hh) Hh := fun _ hz => ⟨hz.1, by linarith [hz.2.1, Hh_pos], hz.2.2⟩

end IGBlueprint.Lib.Wid.N11_1FinRail
