import IGBlueprint.Lib.N78_BdsEnd
import IGBlueprint.Lib.N78_BaxEnd
import IGBlueprint.Lib.N78_BtlEnd
import IGBlueprint.Lib.N78_Bon

/-!
# Node 78.1: `boundary_steps` from the one open statement

`MidSeen`, the middle of a free arc is seen from the side of the receiver, is a clause of `receiver_arc`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Bds

open IGBlueprint IGBlueprint.E3 N78_Dec

theorem boundary_steps_of_mid (hM : MidSeen) (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) :
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) →
      Stepped p e (line e (S.X ω) (S.Γ ω) false, line e (S.X ω) (S.Γ ω) true) :=
  boundary_steps_of N78_Bax.auxReads N78_Btl.tailReads N78_Bon.timesOnce hM p P hp hP J hJ e S

end IGBlueprint.Lib.N78_Bds
