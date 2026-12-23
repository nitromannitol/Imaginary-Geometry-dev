import IGBlueprint.Lib.N79_1StyFre
import IGBlueprint.Lib.N79_1StyIn
import IGBlueprint.Lib.N79_1StyRep
import IGBlueprint.Lib.N79_1StyLor
import IGBlueprint.Lib.N79_1StySpl
import IGBlueprint.Lib.N79_1TrwMis

/-!
# Second line of node 79.1: `StayInAt true`, `StayFreshAt true`, `StayRepeatAt true`

`StayInAt true` from `DiskFollowAt true`, `StayFreshAt true` from `FreshAt true`, and `StayRepeatAt true` from `FreshAt true` and the four parts `LateDoorAt true κ`,
`JoinRootAt true`, `CopyRootAt true`, `LateEventAt true κ`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Sty

open IGBlueprint.Lib.N79_1FedSnd

theorem stayIn_true (hD : DiskFollowAt true) : StayInAt true := stayInAt_of_disk true hD

theorem stayFresh_true (hF : FreshAt true) : StayFreshAt true := stayFreshAt_of true hF

/-- **`StayRepeatAt true` from its four open parts.** -/
theorem stayRepeat_true {κ : ℝ} (hκ : 0 < κ) (h1 : LateDoorAt true κ) (h2 : JoinRootAt true) (h2' : CopyRootAt true)
    (h3 : LateEventAt true κ) (hF : FreshAt true) : StayRepeatAt true :=
  stayRepeatAt_of h1 (rootLateAt_of (hostStepAt_of h2 h2') liftOrderAt hκ) h3 (N79_1Trw.missAt_of hF)

end IGBlueprint.Lib.N79_1Sty
