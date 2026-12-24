import IGBlueprint.Lib.N11_4TrimRegionStep
import IGBlueprint.Lib.N11_4TrimChoicePoly
import IGBlueprint.Lib.N11_4TrimChoiceMeas
import IGBlueprint.Lib.N11_4OurGate

/-! # Node 11.4: our parts for the `.redraw` shape, in one place

Three statements are hypotheses here and are not proved here.

* `Choice.PathStep .redraw` (module `N11_4TrimChoicePoly`).  Owner: c1, who cuts it into OffA (s4),
  OffB (s2) and Finish (c1).
* `Choice.GeomStep .redraw` (module `N11_4TrimChoiceSel`).  Owner: s3, who cuts it into RoomFacts
  (w2), Ends (res-w12) and Chart (s3), team/s3 95aa75852, `geomStep_redraw_of_parts`.
* `TrimAltSidesStep .redraw` (module `N11_4TrimWordStep`).  Owner: c6, from CommonChart (c3).

The word step and the region step also take `GateNear` on the gates of the chord and `CompletionArc`
on the completion, hypotheses until group L gives them with `TrimGateAt` and `TrimCompleted`.

The conclusions are the word step and the region step (with the room clause of the first end, as in
the words group L is to push), the choice step, and the closing of the gates from `TrimGateStmt`.
`ourGate` keeps `TrimGateStmt .redraw` as its premise: group L reports it proved (lean-orch, 03:29
UTC), and that proof is not imported here.

Sources of the copied modules: `N11_4TrimChoiceSel`, `Arc`, `Key`, `Fields`, `Poly` from team/c1
48e4971f2; `N11_4TrimChoiceMeas` from team/s3 a09c971c5; `N11_4TrimWordStep` from team/c6;
`N11_4OurGate` from team/w1 e92d436a0; `N11_4TrimRegionFar` from team/w1 69bfa248c. -/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4W

/-- **The word step** for `.redraw`, with the room clause of the first end. -/
theorem ourWord (hsides : TrimAltSidesStep .redraw) :
    MidSetupAt .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
      J₀.LabelRoom .redraw → ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∀ phys W x₀ R Φ,
        TrimAltSetup J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
        ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x → GateNear J₀ J₁ .redraw phys x →
          CompletionArc J₀ J₁ .redraw R x → TrimWordAt J₀ J₁ .redraw ρ r₀ r₁ N B Φ (trim J₀ J₁ .redraw x) :=
  trimAltWordStep_of_sides hsides

/-- **The region step** for `.redraw`, with the room clause of the first end. -/
theorem ourRegion (hsides : TrimAltSidesStep .redraw) :
    MidSetupAt .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
      J₀.LabelRoom .redraw → ∀ (N : ℕ) (B : ℝ) phys W x₀ R Φ,
        TrimAltSetup J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
        ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x → GateNear J₀ J₁ .redraw phys x →
          CompletionArc J₀ J₁ .redraw R x → TrimWordAt J₀ J₁ .redraw ρ r₀ r₁ N B Φ (trim J₀ J₁ .redraw x) →
          TrimRegionAt J₀ J₁ .redraw phys (farAlt J₀ J₁ .redraw ρ r₀ r₁ N Φ (trim J₀ J₁ .redraw x)) x :=
  trimAltRegionStep_of_sides hsides

/-- **The choice step** for `.redraw`. -/
theorem ourChoice (hpath : Choice.PathStep .redraw) (hgeom : Choice.GeomStep .redraw) :
    TrimAltChoiceStep .redraw :=
  Choice.choiceStep_of_parts (Choice.measStep .redraw) (Choice.existsStep_of_path .redraw hpath)
    (Choice.keyStep .redraw) (Choice.fieldsStep .redraw) hgeom

/-- **The gates of half the width are closed**, for `.redraw`. -/
theorem ourGate : TrimGateStmt .redraw → TrimGateClosedStmt .redraw :=
  trimGate_closed_ofHalf

end IGBlueprint.Lib.N11_4

#print axioms IGBlueprint.Lib.N11_4.ourWord
#print axioms IGBlueprint.Lib.N11_4.ourRegion
#print axioms IGBlueprint.Lib.N11_4.ourChoice
#print axioms IGBlueprint.Lib.N11_4.ourGate
