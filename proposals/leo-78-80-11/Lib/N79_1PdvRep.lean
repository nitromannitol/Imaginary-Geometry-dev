import IGBlueprint.Lib.N79_1Bew
import IGBlueprint.Lib.N79_1CrwEnd
import IGBlueprint.Lib.N79_1FedSnfKer
import IGBlueprint.Lib.N79_1JrwEnd
import IGBlueprint.Lib.N79_1PdvTop
import IGBlueprint.Lib.N79_1StyTop

/-!
# Second line of node 79.1: `StayRepeatAt true` from the disk statement alone

The four parts of `N79_1StyTop.stayRepeat_true` put together: the late door (`N79_1PdvTop`), the two root statements (`N79_1JrwEnd`, `N79_1CrwEnd`) and the late event (`N79_1Bew`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Pdv

/-- `StayRepeatAt true` from `DiskRefAt true`. -/
theorem stayRepeat_ref (hD : N79_1Trw.DiskRefAt true) : N79_1FedSnd.StayRepeatAt true := by
  obtain ⟨κ, h0, h⟩ := lateDoorAt_true
  exact N79_1Sty.stayRepeat_true h0 h (N79_1Jrw.joinRootAt_true hD) (N79_1Crw.copyRootAt_true hD) (N79_1Bew.lateEventAt true κ) N79_1FedSnf.freshAt_true

end IGBlueprint.Lib.N79_1Pdv
