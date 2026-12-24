import IGBlueprint.Lib.N72_8FinSta
import IGBlueprint.Lib.N72_6FinText
import IGBlueprint.Lib.N72_6FinReaDefs

/-!
# Node 72.1: the text and the open parts

`Statement` is `n72_1` of the shared main (`S72Cone`, `S72ConeData`), over the names of 72.0, 72.3, 72.6 and 72.8. The four `…Part p` are the hypotheses of the assembly
for one profile `p`; each is an existing text of 72.8 or 72.6, and each is asked only in the case of `c` in which it is not proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N72_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin (markedLaw)
open IGBlueprint.Lib.N72_3Fin (shape banks)
open IGBlueprint.Lib.N72_0Fin (Germs)
open IGBlueprint.Lib.N72_8Fin (WalkTests Full Graph Starts GraphClause ExitClause)

/-- Their `ConeProfile.Completed`. -/
def Completed (p : ConeProfile) (T : WalkTests) (x : DiskPair) :=
  let Z := banks p x
  shape p x Z ∧ Germs p x Z ∧ (∀ s, Graph p T x s (Z s)) ∧
    (p.r = p.a₀ → ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
      ((Z .left).part 0 t).map coneProjection = ((Z .right).part 0 v).map coneProjection) ∧
    ∀ s, BackwardsOn (p.lift x) (Z s)

/-- **72.1** in the wording of the shared main. -/
def Statement : Prop := ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r →
  AEMeasurable (banks p) (markedLaw p) ∧
    (∀ T : WalkTests, Full (dual p.K) T → ∀ᵐ x ∂markedLaw p, Completed p T x) ∧
    Conditional (markedLaw p) (banks p) id (N72_6Fin.componentLaw p)

/-! ### The open parts, for one profile -/

/-- First clause of 72.8, below `avoid K`. -/
def GraphPart (p : ConeProfile) : Prop := p.c < avoid p.K → GraphClause p

/-- Fourth clause of 72.8. -/
def ExitPart (p : ConeProfile) : Prop := ExitClause p

/-- The clear walks of 72.6 along the banks, below `avoid K`. -/
def ClearPart (p : ConeProfile) : Prop := p.c < avoid p.K → N72_6Fin.ClearAt p

/-- `StartStep` of 72.8 at the critical weight `p.r = p.a₀`: each bank begins with an arc of its source ray. -/
def StartPart (p : ConeProfile) : Prop := p.r = p.a₀ → ∀ᵐ x ∂markedLaw p, Starts p x (banks p x)

end IGBlueprint.Lib.N72_1Fin
