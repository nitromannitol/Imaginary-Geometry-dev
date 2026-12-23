import IGBlueprint.Lib.N72_8FinLjt
import IGBlueprint.Lib.N72_8FinDrcAsm
import IGBlueprint.Lib.N72_8FinDrp
import IGBlueprint.Lib.N72_8FinDrl
import IGBlueprint.Lib.N72_8FinLjs
import IGBlueprint.Lib.N72_7FinKmo
import IGBlueprint.Lib.N72_7FinKgr
import IGBlueprint.Lib.N72_7FinKls
import IGBlueprint.Lib.N72_7FinAsm
import IGBlueprint.Lib.N72_7FinKmh
import IGBlueprint.Lib.N72_7FinKfa
import IGBlueprint.Lib.N72_7FinKsi
import IGBlueprint.Lib.N72_7FinKsu
import IGBlueprint.Lib.N72_7FinKme
import IGBlueprint.Lib.N72_7FinKlpLin
import IGBlueprint.Lib.N72_8FinDry
import IGBlueprint.Lib.N72_8FinTsnRep
import IGBlueprint.Lib.N72_8FinBkt
import IGBlueprint.Lib.N72_7FinEndFlk
import IGBlueprint.Lib.N72_8FinLjnEnd
import IGBlueprint.Lib.N72_8FinTopHel
import IGBlueprint.Lib.N72_6FinHlr
import IGBlueprint.Lib.N72_8FinEndOne
import IGBlueprint.Lib.N72_7FinEndAbv
import IGBlueprint.Lib.N72_7FinEndCrt
import IGBlueprint.Lib.N72_8FinGmx
import IGBlueprint.Lib.N72_8FinGorCrn
import IGBlueprint.Lib.N72_8FinWca
import IGBlueprint.Lib.N72_8FinWryCha
import IGBlueprint.Lib.N72_8FinOry
import IGBlueprint.Lib.N72_8FinLan
import IGBlueprint.Lib.N72_8FinLst
import IGBlueprint.Lib.N72_8FinCpr
import IGBlueprint.Lib.N72_8FinFtrNea
import IGBlueprint.Lib.N72_8FinCdn
import IGBlueprint.Lib.N72_8FinSst
import IGBlueprint.Lib.N72_8FinDck
import IGBlueprint.Lib.N72_8FinDckRel
import IGBlueprint.Lib.N72_8FinFsc
import IGBlueprint.Lib.N72_8FinRidTwn
import IGBlueprint.Lib.N72_8FinRidStp

/-!
# Nodes 72.8, 72.6 and 72.1 from the ground inputs and the open parts

`Rest` lists all open parts. `Tp.ground` turns the ground inputs into the forms which the parts use. **`n72_8_of_rest`, `n72_6_of_rest`, `n72_1_of_rest`** are the exact texts of the
three nodes.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib

/-- **The open parts of node 72.8.** -/
structure Rest : Prop where
  /-- The landings over the circle: the turned walk at the cut. -/
  turn : TurnSeenT

theorem flankA (h42 : N72_2Fin.Open42_2L) : N72_7Fin.Kfl.FlankA := N72_7Fin.Kfa.flankA_of h42 N72_7Fin.Kmo.misLo N72_7Fin.Kmh.misHi N72_7Fin.Kls.landStep

theorem sideP (h42 : N72_2Fin.Open42_2L) : N72_7Fin.Fkr.SideP :=
  N72_7Fin.Ksi.sideP_of_parts h42 N72_7Fin.Ksu.survP N72_7Fin.Ksi.Kgr.gridP N72_7Fin.Ksi.meetP N72_7Fin.Klp.lineP

namespace Tp

variable (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
  (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)

theorem goStepC : GoStepC := goStepC_of Rid.goOfRid (goRealC_of goCorner goMixed)

include hs h2 h3 h4 h25 h35 h42 h46

theorem strip : N72_3Fin.Roo.StripLaw := Fts.stripLaw_of_nodes hs h2 h3 h4 h25 h35 h42 h46

theorem merge : N72_4Fin.Merge := Lnr.merge_of hs h2 h3 h4 h25 h35 h42 h46

/-- The landings over the circle. -/
theorem landSeen (o : Rest) : LandRealSeen :=
  landSeenT_of_parts (landJoinT (N72_2Fin.legal_of_42 h42) (merge hs h2 h3 h4 h25 h35 h42 h46)) o.turn (Dck.copyReal (N72_2Fin.legal_of_42 h42)) (Cdn.curDown_of (N72_2Fin.legal_of_42 h42))

/-- The copy of the lap at the critical weight. -/
theorem copyRun : Inn.CopyRun := Dck.copyRun_of (N72_2Fin.legal_of_42 h42) (strip hs h2 h3 h4 h25 h35 h42 h46) (flankA (N72_2Fin.legal_of_42 h42)) (N72_7Fin.flankB (N72_2Fin.legal_of_42 h42)) (sideP (N72_2Fin.legal_of_42 h42))

theorem copyVisit : Inn.CopyVisit := Dck.copyVisit_of (N72_2Fin.legal_of_42 h42) (strip hs h2 h3 h4 h25 h35 h42 h46) (flankA (N72_2Fin.legal_of_42 h42)) (N72_7Fin.flankB (N72_2Fin.legal_of_42 h42)) (sideP (N72_2Fin.legal_of_42 h42))

/-- The held stage at the copy of the foot. -/
theorem copyStage : CopyStage :=
  Fsc.copyStage_of (N72_2Fin.legal_of_42 h42) (flankA (N72_2Fin.legal_of_42 h42)) (N72_7Fin.flankB (N72_2Fin.legal_of_42 h42)) (sideP (N72_2Fin.legal_of_42 h42)) (N72_7Fin.Kwc.wallCopy_of (strip hs h2 h3 h4 h25 h35 h42 h46)) Fsc.backTurn

/-- The held stage at the foot. -/
theorem footStage : Ftr.FootStageCrit :=
  Fsc.footStageCrit_of (N72_2Fin.legal_of_42 h42) (flankA (N72_2Fin.legal_of_42 h42)) (N72_7Fin.flankB (N72_2Fin.legal_of_42 h42)) (sideP (N72_2Fin.legal_of_42 h42)) (N72_7Fin.Kwc.wallCopy_of (strip hs h2 h3 h4 h25 h35 h42 h46)) Fsc.backTurn

theorem innerOpen : InnerOpen :=
  innerOpen_rest (N72_2Fin.legal_of_42 h42) (strip hs h2 h3 h4 h25 h35 h42 h46) (merge hs h2 h3 h4 h25 h35 h42 h46) (N72_7Fin.flankStep (N72_2Fin.legal_of_42 h42) (strip hs h2 h3 h4 h25 h35 h42 h46)) (flankA (N72_2Fin.legal_of_42 h42)) (N72_7Fin.flankB (N72_2Fin.legal_of_42 h42)) (sideP (N72_2Fin.legal_of_42 h42)) (copyRun hs h2 h3 h4 h25 h35 h42 h46)

theorem innerVisit (o : Rest) : InnerVisit :=
  innerVisit_rest (N72_2Fin.legal_of_42 h42) (strip hs h2 h3 h4 h25 h35 h42 h46) (merge hs h2 h3 h4 h25 h35 h42 h46) (N72_7Fin.flankStep (N72_2Fin.legal_of_42 h42) (strip hs h2 h3 h4 h25 h35 h42 h46)) (flankA (N72_2Fin.legal_of_42 h42)) (N72_7Fin.flankB (N72_2Fin.legal_of_42 h42)) (sideP (N72_2Fin.legal_of_42 h42)) (copyRun hs h2 h3 h4 h25 h35 h42 h46) (copyVisit hs h2 h3 h4 h25 h35 h42 h46)
    (landSeen hs h2 h3 h4 h25 h35 h42 h46 o)

theorem wallRay (o : Rest) : WallRay :=
  wallRay_of (N72_2Fin.legal_of_42 h42) (Dry.wallMeet_of_parts (strip hs h2 h3 h4 h25 h35 h42 h46) Drl.lineRay (Drc.pastChart (strip hs h2 h3 h4 h25 h35 h42 h46)) (Drp.planeToDisk (strip hs h2 h3 h4 h25 h35 h42 h46)) chartRay) (innerOpen hs h2 h3 h4 h25 h35 h42 h46)

theorem footStep : N72_7Fin.FootStep :=
  Fts.footStep_of_open (N72_2Fin.legal_of_42 h42) (strip hs h2 h3 h4 h25 h35 h42 h46) (N72_7Fin.flankStep (N72_2Fin.legal_of_42 h42) (strip hs h2 h3 h4 h25 h35 h42 h46)) (flankA (N72_2Fin.legal_of_42 h42)) (N72_7Fin.flankB (N72_2Fin.legal_of_42 h42)) (sideP (N72_2Fin.legal_of_42 h42))

/-- Before the seam. -/
theorem innerStep (o : Rest) : InnerStep' := by
  have hW := wallRay hs h2 h3 h4 h25 h35 h42 h46 o
  exact innerStep'_of (N72_2Fin.legal_of_42 h42) ridOfSeen (innerOpen hs h2 h3 h4 h25 h35 h42 h46)
    (landRid_of (oldRay h42) hW (landStage (merge hs h2 h3 h4 h25 h35 h42 h46))) (copyRid_of (oldRay h42) hW (copyStage hs h2 h3 h4 h25 h35 h42 h46)) (landReal_of_seen (landSeen hs h2 h3 h4 h25 h35 h42 h46 o))

/-- At the seam. -/
theorem seamStep (o : Rest) : SeamStepC := by
  have hW := wallRay hs h2 h3 h4 h25 h35 h42 h46 o
  exact seamStepC_of (N72_2Fin.legal_of_42 h42) (startRid_of (oldRay h42) hW startStage)
    (Ftr.footRid_of_parts (N72_2Fin.legal_of_42 h42) (N72_7Fin.flankStep (N72_2Fin.legal_of_42 h42) (strip hs h2 h3 h4 h25 h35 h42 h46)) (footStage hs h2 h3 h4 h25 h35 h42 h46) (oldRay h42) hW) (critCorner_of N72_7Fin.cornerStep)

theorem readStep (o : Rest) : N72_6Fin.ReadStep :=
  readStep_of_inner hs h2 h3 h4 h25 h35 h42 h46 (innerStep hs h2 h3 h4 h25 h35 h42 h46 o) (innerOpen hs h2 h3 h4 h25 h35 h42 h46)

theorem graphClause (o : Rest) {p : ConeProfile} (hp : p.good) (hr : p.a₀ ≤ p.r) : GraphClause p :=
  graphClause'_of hs h2 h3 h4 h25 h35 h42 h46 (footStep hs h2 h3 h4 h25 h35 h42 h46) N72_7Fin.aboveStep N72_7Fin.criticalStep (innerVisit hs h2 h3 h4 h25 h35 h42 h46 o) hp hr

theorem exitClause (o : Rest) {p : ConeProfile} (hp : p.good) (hr : p.a₀ ≤ p.r) : ExitClause p :=
  exitClauseC_of hs h2 h3 h4 h25 h35 h42 h46 ridOfSeen goStepC (seamStep hs h2 h3 h4 h25 h35 h42 h46 o) (innerStep hs h2 h3 h4 h25 h35 h42 h46 o) mirStep' hp hr

end Tp

variable (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
  (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
include hs h2 h3 h4 h25 h35 h42 h46

/-- **72.8** from the ground inputs and the open parts. -/
theorem n72_8_of_rest (o : Rest) : Statement :=
  statement_of_clauses (fun _ hp hr => Tp.graphClause hs h2 h3 h4 h25 h35 h42 h46 o hp hr)
    (fun _ hp hr => known_of_inputs hs h2 h3 h4 h25 h35 h42 h46 hp hr)
    (fun _ hp hr => localClauseC_of hs h2 h3 h4 h25 h35 h42 h46 ridOfSeen Tp.goStepC (Tp.seamStep hs h2 h3 h4 h25 h35 h42 h46 o)
      (Tp.innerStep hs h2 h3 h4 h25 h35 h42 h46 o) mirStep' hp hr)
    (fun _ hp hr => Tp.exitClause hs h2 h3 h4 h25 h35 h42 h46 o hp hr)

/-- **72.6** from the ground inputs and the open parts. -/
theorem n72_6_of_rest (o : Rest) : N72_6Fin.Statement :=
  n72_6_of' hs h2 h3 h4 h25 h35 h42 h46 (Tp.readStep hs h2 h3 h4 h25 h35 h42 h46 o) fun _ hp => Tp.exitClause hs h2 h3 h4 h25 h35 h42 h46 o hp.1 hp.2.1

/-- **72.7** from the ground inputs alone. -/
theorem n72_7_top : N72_7Fin.Statement :=
  N72_7Fin.statement_of_parts hs h2 h3 h4 h25 h35 h42 h46 (Tp.footStep hs h2 h3 h4 h25 h35 h42 h46) N72_7Fin.aboveStep N72_7Fin.criticalStep

/-- **72.1** from the ground inputs and the open parts. -/
theorem n72_1_of_rest (o : Rest) : N72_1Fin.Statement :=
  n72_1_of' hs h2 h3 h4 h25 h35 h42 h46 (fun _ hp hr _ => Tp.graphClause hs h2 h3 h4 h25 h35 h42 h46 o hp hr)
    (fun _ hp hr => Tp.exitClause hs h2 h3 h4 h25 h35 h42 h46 o hp hr) (Tp.readStep hs h2 h3 h4 h25 h35 h42 h46 o)
    (fun _ hp hr _ => starts hs h2 h3 h4 h25 h35 h42 h46 (startStep hs h2 h3 h4 h25 h35 h42 h46) hp hr)

end IGBlueprint.Lib.N72_8Fin
