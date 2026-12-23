import IGBlueprint.Lib.N72_7FinText
import IGBlueprint.Lib.N72_4FinRec

/-!
# Node 72.7: the parts

`Cur`: what is known of the current disk at the increasing collision (72.3, 72.5, first half of 72.6). The parts, each a `def … : Prop` which stands alone:
* `FootStep`: the right bank follows its walk through the foot.
* `AboveStep`: above the critical weight the left bank follows its walk through the start of the lap. `CriticalStep`: the same at the critical weight.
All facts are asked at the increasing collision only.

A chart whose domain has the bank itself as an edge does not serve in `Passes`: the walk is then straight, and `Calibrated` would give the bank a tangent. So near one time of
the piece the bank must run inside the domain of the walk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)

/-- The current disk of a record, with the old lap, the gluing and the band from the root. -/
structure Cur (p : ConeProfile) (S : WalkTests) (x : DiskPair) (d : ConeCollision) : Prop where
  rcd : d.record p x
  lap : OldLap d S p x
  glu : glued d p x
  root : N72_3Fin.Rec4.Rt p d

/-- **The passage through the foot.** -/
def FootStep : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t = d.embed (realPt d.foot) → Visit p S x .right (banks p x .right) t

/-- **The passage through the start of the lap above the critical weight.** -/
def AboveStep : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start → Visit p S x .left (banks p x .left) t

/-- **The passage through the start of the lap at the critical weight.** -/
def CriticalStep : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start → Visit p S x .left (banks p x .left) t

end IGBlueprint.Lib.N72_7Fin
