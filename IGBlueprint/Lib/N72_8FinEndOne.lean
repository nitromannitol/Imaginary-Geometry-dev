import IGBlueprint.Lib.N72_8FinInn
import IGBlueprint.Lib.N72_8FinRun
import IGBlueprint.Lib.N72_8FinSlrRun
import IGBlueprint.Lib.N72_8FinWlr
import IGBlueprint.Lib.N72_8FinLnr
import IGBlueprint.Lib.N72_8FinFts
import IGBlueprint.Lib.N72_8FinStnEnd
import IGBlueprint.Lib.N72_8FinRebDefs
import IGBlueprint.Lib.N72_8FinGorHelRed
import IGBlueprint.Lib.N72_8FinHelMir

/-!
# Node 72.8, first clause: all proved parts are filled in

Open are `FlankStep`, `FlankA`, `FlankB`, `SideP` (the foot, the same as in 72.7), `CopyRun`, `CopyVisit` (the copy of the lap at the critical weight) and
`LandRealSeen` (the landings over the circle, `landSeen_of_parts`). `Open42_2L`, `StripLaw`, `Merge` are ground inputs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)

theorem slitRun (hL : N72_3Fin.Roo.StripLaw) : Inn.SlitRun := Slr.slitRun_of Slr.rideRun (wallRide_of hL)

/-- The two forms of the clause at the real landings. -/
theorem landReal_of_seen (h : LandRealSeen) : LandReal := fun p hp S hS => by
  filter_upwards [h p hp S hS] with x a hf hs d hd s c hc e t ht y z h1 h2 using SeenP.of_seen (a hf hs d hd s c hc e t ht y z h1 h2)

theorem innerOpen_rest (h42 : N72_2Fin.Open42_2L) (hL : N72_3Fin.Roo.StripLaw) (hM : N72_4Fin.Merge) (s1 : N72_7Fin.Fnr.FlankStep)
    (sA : N72_7Fin.Kfl.FlankA) (sB : N72_7Fin.Kfl.FlankB) (s5 : N72_7Fin.Fkr.SideP) (c1 : Inn.CopyRun) : InnerOpen :=
  Inn.innerOpen_of h42 Inn.runUniq (slitRun hL) (Lnr.landRun_of hM) (Fts.footRun_of_split h42 hL s1 sA sB s5) Stn.startRun c1

theorem innerVisit_rest (h42 : N72_2Fin.Open42_2L) (hL : N72_3Fin.Roo.StripLaw) (hM : N72_4Fin.Merge) (s1 : N72_7Fin.Fnr.FlankStep)
    (sA : N72_7Fin.Kfl.FlankA) (sB : N72_7Fin.Kfl.FlankB) (s5 : N72_7Fin.Fkr.SideP) (c1 : Inn.CopyRun) (c2 : Inn.CopyVisit) (h : LandRealSeen) : InnerVisit :=
  Inn.innerVisit_of h42 Inn.runUniq (slitRun hL) (Lnr.landRun_of hM) (Fts.footRun_of_split h42 hL s1 sA sB s5) Stn.startRun c1 c2 (landReal_of_seen h)

end IGBlueprint.Lib.N72_8Fin
