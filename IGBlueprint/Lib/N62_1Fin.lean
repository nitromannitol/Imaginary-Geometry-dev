import IGBlueprint.Lib.N62_1FinDefs
import IGBlueprint.Lib.N62_1FinNul
import IGBlueprint.Lib.N35_3DiskField
import IGBlueprint.Lib.N62_1FinJmp

/-!
# Node 62.1

`circle_of`: the first clause for every version of the radial target. `circleStep`, `jumpStep`: the two steps. `statement`: the node.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace IGBlueprint.Lib.N62_1Fin
open IGBlueprint IGBlueprint.Lib

variable {K : ℝ}

/-- **The first clause** for every version of the path which is read from the field. -/
theorem circle_of (hK : narrow K) {w : Word} (hw : w.returnRange K) {u : ℂ} (hu : u ∈ H) {F : DiskField → Radial}
    (hF : DiskVersion K 0 (w.diskConstant K u) (w.circular K u) F) :
    ∀ᵐ g ∂w.field K, circleNull ((F (diskTargetField K u g)).path.trace ∩ unitCircle) :=
  field_of_radial (fun K w hK hw u hu ha => N35_3.diskField35 K w hK hw u hu ha) hK (branching_of hK hw) hu hF (radial_null hK hw hu)

theorem legal_circ (hK : narrow K) {w : Word} (hw : w.returnRange K) {u : ℂ} (hu : u ∈ H) : (w.circular K u).legal :=
  (N35_3.circular35 K w hK.1 (branching_of hK hw) u hu).1

theorem pos_of (hK : narrow K) : 0 < K := by linarith [hK.1]

theorem circleStep : CircleStep := fun K hK w hw u hu =>
  circle_of hK hw hu (F := fun d => IGBlueprint.jointDisk K 0 ((w.diskConstant K u, w.circular K u), d))
    ((jointDisk_spec (b := 0) (pos_of hK)).2 (w.diskConstant K u) (w.circular K u) (legal_circ hK hw hu))

theorem jumpStep : JumpStep := fun _ hK _ hb _ hz _ => jumps (flowing_dual hK) hb hz

/-- **Node 62.1**, western and eastern arriving flanks. -/
theorem statement : Statement := statement_of circleStep jumpStep

end IGBlueprint.Lib.N62_1Fin
