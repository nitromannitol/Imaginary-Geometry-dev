import IGBlueprint.Lib.N11_4TgaAsm
import IGBlueprint.Lib.N11_4TgaCut
import IGBlueprint.Lib.N11_4Tgf
import IGBlueprint.Lib.N11_4TggStp
import IGBlueprint.Lib.N11_4Tgi
import IGBlueprint.Lib.N11_4Tgh
import IGBlueprint.Lib.N11_4Tgj

/-! # Node 11.4: `TrimGateStmt .redraw` from L1

The parts which are theorems are put into `trimGate_of`: L0, L2 (`N11_4Tgf`), L3 (`N11_4Tgg`), L4 (`N11_4Tgh`), L5 from L4 (`N11_4Tgi`), L6 (`N11_4Tgj`), T1 (`faceStep`), T2 (`shutStep`).
Left is L1 `HullStep .redraw`, the finitely many pairs of sets. -/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N11_4Tga
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfg

/-- **L3**, from the clause `turns` of `Hull`. -/
theorem siteStep : SiteStep .redraw := fun _ _ E _ _ _ _ _ _ _ _ _ _ _ _ ok hx _ _ _ _ _ _ H s => N11_4Tgg.site_of E ok hx H H.turns s

/-- **L5**, from L4 and the clause `exit` of `Hull`. -/
theorem exitStep : ExitStep .redraw := N11_4Tgi.exitStep_of N11_4Tgh.orderStep fun _ _ _ _ _ _ H => H.exit

/-- **The gates of the trimmed record** at the redrawn chord, from L1. -/
theorem trimGate_of_hull (h1 : HullStep .redraw) : TrimGateStmt .redraw :=
  trimGate_of faceStep shutStep (N11_4Tgf.fitsStep _) h1 N11_4Tgf.arcStep siteStep N11_4Tgh.orderStep exitStep N11_4Tgj.readStep

end IGBlueprint.Lib.N11_4Tga
