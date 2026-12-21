import IGBlueprint.Fillings
import IGBlueprint.RegularStarts

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Define the continued order without referring to the visiting
times of a plane contour. Add leaves in a normalized disk by joining
ordinary interior graphs to inherited leaves before local exit.
Continue along the merged branch, including its bank attachment.
The order of the approximating leaves is the tree rotation order. -/

def TravelDisk.launch (B : TravelDisk) (k θ : ℝ) (z : ℂ) (h : HField) :=
  let p := Seed.flow k 0 0
  let g := moveField (around B.collar z) z (θ*chi k) h
  (B.graph k z (reduceField p.r g)).map (translate z)

def Curve.sharesEarly (a b : Curve) (V : Region) :=
  ∃ s ∈ Ioo 0 1, ∃ t ∈ Ioo 0 1, ∃ u ∈ Ioo s 1, ∃ v ∈ Ioo t 1,
    (a.part 0 u).trace ∪ (b.part 0 v).trace ⊆ V ∧ a.part s u = b.part t v

structure Graft where
  k : ℝ
  h : HField
  f : SphereMap
  z : SeedList
  L : Tree
  R : Tree

namespace Graft

def reaches (d : Graft) (x : ℂ) (m : ℕ) (δ : ℝ) :=
  ∃ B : TravelDisk, B.allowed hWin ∧ x ∈ points B.inside ∧ B.r < δ ∧
    ∀ e : Side, let θ := e.select (π/2) (-π/2)
      let a := (B.launch d.k θ x d.h).map d.f
      let b := planeBranch (d.z m) (e.select d.L d.R m)
      a.sharesEarly b (d.f '' onSphere B.inside)

def realizes (d : Graft) (q : SeedList) (r : LeafOrder) :=
  (∀ i, ∀ δ : ℝ, 0 < δ → ∃ m, d.reaches (q i) m δ) ∧
  ∀ i j, i ≠ j → ∃ δ : ℝ, 0 < δ ∧
    ∀ m n, d.reaches (q i) m δ → d.reaches (q j) n δ →
      (r i j ↔ leftOrder d.k d.z d.L m n) ∧ (r i j ↔ rightOrder d.k d.z d.R m n)

end Graft

/-- h in Graft is unsigned. The graph G takes the signed field.
The marked walls, both ends and the scale are chosen before exposing
the component noise. All prescribed half-plane labels are allowed. -/
def continuedOrder (K : ℝ) (G : HGraph) :=
  let k := dual K
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (z : SeedList)
    (h : Ω → PlaneField) (L R : Ω → Tree), WholeTrees k P z h L R →
  ∀ (i : ℕ) (q : SeedList), inHalf q →
    ∀ᵐ x ∂P,
      let d := ((L x i).ground, (L x i).companion (R x i))
      let h₀ := (L x i).groundField (.flow k 0 0) (h x)
      let c := ordinaryContour k (h x)
      ∀ l : Lens, l.atWalls k d .right → l.scaled →
        let H₀ := l.unsigned k (z i) h₀
        let A := l.traversalOf (z i) (c.side (z i) .right)
        let B : Graft := ⟨k,H₀,l.chartAt (z i),z,L x,R x⟩
        A = G (-H₀) ∧ A.denseVisits q ∧ B.realizes q (A.visitOrder q)

def scaleField (s : ℝ) (h : HField) := pullAdd hWin (fun z => s*z) 0 h

def intrinsicPlain (K : ℝ) (G : HGraph) :=
  FillingGraph K .bare G ∧ continuedOrder K G ∧
  (∀ s : ℝ, 0 < s → ∀ᵐ h ∂Word.bare.field K,
    (G (scaleField s h)).map (dilation s) = G h) ∧
  (8 ≤ K → G =ᵐ[Word.bare.field K] graphPath K .bare)

def plainFill (K : ℝ) := Classical.epsilon (intrinsicPlain K)

end IGBlueprint
