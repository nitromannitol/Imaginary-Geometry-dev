import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.LowStopsData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S64TurnData

/-! Copies from `IGBlueprint/S68OrderData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def stoppedFilling (K : ℝ) (w : Word) (G : HGraph) :=
  jordanFilling K w G ∧
  ∀ z, inHalf z → ∀ᵐ g ∂w.field K, ∀ i j,
    i ≠ j → ((G g).visitOrder z i j ↔ stoppedPrecedes K w g (z i) (z j))

def rectangleSide (e : Side) (vertical : Bool) : Region :=
  let x : ℝ := e.select 0 1
  (fun t : ℝ => pt (if vertical then x+t*Complex.I else t+x*Complex.I)) '' Ioo 0 1

def crossesRectangle (A : Curve) (f : SphereMap) (vertical : Bool) :=
  let R := pt '' {z : ℂ | z.re ∈ Ioo 0 1 ∧ z.im ∈ Ioo 0 1}
  let L := f '' rectangleSide .left vertical
  let H := f '' rectangleSide .right vertical
  A.openTrace ⊆ f '' R ∧
    ((A.start ∈ L ∧ A.finish ∈ H) ∨ (A.start ∈ H ∧ A.finish ∈ L))

def noRectangleCrossing (A : Curve) :=
  ∀ f : SphereMap,
    let R := pt '' {z : ℂ | z.re ∈ Icc 0 1 ∧ z.im ∈ Icc 0 1}
    ContinuousOn f R → InjOn f R →
      ∀ a b c d : ℝ, a ∈ unitInterval → b ∈ unitInterval →
        c ∈ unitInterval → d ∈ unitInterval → a < b → b < c → c < d →
        ∀ v : Bool, crossesRectangle (A.part a b) f v →
          ¬ crossesRectangle (A.part c d) f (!v)

def noCrossingIntervals (A : Curve) (f : SphereMap) :=
  ∀ a b c d : ℝ, a ∈ unitInterval → b ∈ unitInterval →
    c ∈ unitInterval → d ∈ unitInterval → a < b → b < c → c < d →
    let T := fun x : ℂ => value (f (A.run x.re))-value (f (A.run x.im))
    let P := (linePiece a b).map (fun x => pt ((value x).re+c*Complex.I))
    let Q := (linePiece c d).map (fun x => pt (b+(value x).re*Complex.I))
    let R := (linePiece b a).map (fun x => pt ((value x).re+d*Complex.I))
    let S := (linePiece d c).map (fun x => pt (a+(value x).re*Complex.I))
    let L := ((P.join Q).join (R.join S)).map (pt ∘ T ∘ value)
    pt 0 ∉ L.trace → L.winds 0 0

end IGBlueprint

end

end
