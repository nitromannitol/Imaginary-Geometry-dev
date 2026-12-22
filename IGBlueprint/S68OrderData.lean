import IGBlueprint.LowStopsData
import IGBlueprint.S64CellData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def WitnessStops (d : TargetFrame) (u : ℂ) (C : Chamber) (D₀ : RoundCell) :=
  let q := d.relative D₀ u
  let F := d.toCell D₀
  let h := d.gapField D₀
  let P := (fusedAt d.K d.w d.g u).past
  let e := if d.e = pole then (0 : ℝ) else -d.p⁻¹
  ∀ s : Side,
    let A := stoppedArm d.K (D₀.b.innerWord d.K) q h s
    let B := stoppedArm d.K d.w u d.g s
    let Y := d.ambient s
    let S := {x : ℝ | realPt x ∈ exchange '' P.trace ∧
      if s = .right then max 0 e < x else x < min 0 e}
    ∃ p ∈ S, (if s = .right then IsLeast S p else IsGreatest S p) ∧
      B.finish = exchange (realPt p) ∧
      ∃ T : Curve, T.subarc Y ∧ B = (A.map F).join T

def regularFlanks (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  let X := stoppedArm K w u g
  ∀ C ∈ componentsOf (half \ ((X .left).trace ∪ (X .right).trace)),
    ∃ s : Side, ∃ r ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo r 1,
      let A := (X s).part r t
      A.Simple ∧ A.trace ⊆ half ∩ frontier C ∧
      Disjoint A.openTrace ((X s.opp).trace ∪
        ((X s).part 0 r).trace ∪ ((X s).part t 1).trace) ∧
      ∀ E, exteriorClose K w u g E → ∀ z ∈ H,
        pt z ∈ A.openTrace →
          ∃ V W : Set ℂ, IsOpen V ∧ IsOpen W ∧
            z ∈ closure V ∩ closure W ∧ Disjoint V W ∧
            (∀ v ∈ V, ∀ y ∈ W,
              (stoppedLoop K w u g E).indexAt v =
              (stoppedLoop K w u g E).indexAt y + 1) ∧
            pt '' (V ∪ W) ⊆ half \ ((X .left).trace ∪ (X .right).trace) ∧
            (pt '' V ⊆ C ∨ pt '' W ⊆ C)

def stoppedCode (K : ℝ) (w : Word) (z : SeedList) (g : HField) :=
  fun i (s : Side) => stoppedArm K w (z i) g s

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
