import IGBlueprint.Lib.N11_4SdvAll
import IGBlueprint.Lib.N11_4SdmFin
import IGBlueprint.Lib.N11_4ScwCap
import IGBlueprint.Lib.N11_4Sqa
import IGBlueprint.Lib.N11_4Sqb
import IGBlueprint.Lib.N11_4SqcRun
import IGBlueprint.Lib.N11_4SqdFam
import IGBlueprint.Lib.N11_4SqeTop
import IGBlueprint.Lib.N11_4SqfEnd
import IGBlueprint.Lib.N11_4SqhFin
import IGBlueprint.Lib.N11_4SrcGat
import IGBlueprint.Lib.N11_4ShbEnd
import IGBlueprint.Lib.N11_4SrjEnd

/-! # Node 11.4, the two walks

`capWish`: the stroke stays in the cap of the comparisons (`N11_4Scw.capWish_of`, from the steps of the gates and of the records). `midPartA`: **the middle of a
walk**, from `capWish`, `N11_4Shb.chainPart` (the walk is drawn in strokes) and `N11_4Srj.seenPart` (what is seen from the gates). `walkFor`: **`WalkFor`**, both
walks, for the labels `AdmUsedK`. Nothing is left as a hypothesis; the three hypotheses on `k` and `p` are those of node 11.4. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Sqt
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Gek

variable {i : Bool} {k : ℝ} {p : Profile}

/-- **The comparisons at the gates.** -/
theorem capWish (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) : N11_4Sdm.CapWish AdmUsedK i k p :=
  N11_4Scw.capWish_of hk N11_4Sqa.shutStep N11_4Sqb.nextStep N11_4Sqc.runStep N11_4Sqh.locStepF N11_4Sqh.sealStepF N11_4Sqd.famStep
    (N11_4Src.gateStep i k p) (N11_4Sqe.lawStep hk hp h1) (N11_4Sqf.recStep hk hp h1)

/-- **The middle of a walk.** -/
theorem midPartA (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) : N11_4Sde.MidPartA AdmUsedK i k p :=
  N11_4Sdm.midPartA_of_open hk (capWish hk hp h1) (N11_4Shb.chainPart hk hp h1) (N11_4Srj.seenPart i k p)

/-- **The two walks.** -/
theorem walkFor : R11w.Jn.WalkFor AdmUsedK :=
  N11_4Sdv.walkFor_of_mid (fun _ _ hk hp h1 => midPartA hk hp h1) fun _ _ hk hp h1 => midPartA hk hp h1

end IGBlueprint.Lib.N11_4Sqt
