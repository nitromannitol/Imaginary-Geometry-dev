import IGBlueprint.Lib.N78_RcvArc
import IGBlueprint.Lib.N78_BdsMid
import IGBlueprint.Lib.N78_BdsOne

/-!
# Node 78.1: `MidSeen` and `boundary_steps` without hypotheses

`receiver_arc` is proved by the other group (`N78_Rcv*`, their text and proof). It gives `MidSeen`, the last open input of `boundary_steps`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Rcv

open IGBlueprint IGBlueprint.E3

theorem receiverArc : N78_Bds.ReceiverArc := fun e x γ h j => receiver_arc e x γ h j

theorem midSeen : N78_Bds.MidSeen := N78_Bds.midSeen_of receiverArc

theorem boundary_steps (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) :
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) →
      Stepped p e (line e (S.X ω) (S.Γ ω) false, line e (S.X ω) (S.Γ ω) true) :=
  N78_Bds.boundary_steps_of_mid midSeen p P hp hP J hJ e S

end IGBlueprint.Lib.N78_Rcv
