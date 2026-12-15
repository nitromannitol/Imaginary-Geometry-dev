import IGBlueprint.S61Jump
import IGBlueprint.S59Deck

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Move the balancing weight to the midpoint of the surviving
original arc. In OneCut only this auxiliary mark is needed, and
the inverse Loewner map still comes from the actual driver. -/

def Fusion.midCut (d : Fusion) (t : ℝ≥0) : OneCut :=
  let j := d.a.data.length - 1
  let m := fun s => (d.r.V 0 s + d.r.V j s)/2
  ⟨d.u,{d.r with V := fun _ => m},0,t⟩

def OneCut.suffixPath (a : OneCut) :=
  (a.r.rest a.t).path.map (InverseOn a.F (closure half))

def agreesNear (g h : HField) (A : Region) :=
  ∃ U : Region, IsOpen U ∧ A ⊆ U ∧
    let V := win (H ∩ pt ⁻¹' U)
    restrictField V g = restrictField V h

def OneCut.plainMatch (a : OneCut) (K : ℝ) (g h : HField) :=
  let v := a.v
  let Z := geometricBanks K .bare v h
  let Y := a.suffixPath.map (roundIn v)
  let X := coverTrace v Y
  let E := X.trace ∪ Z.rim
  let V := coverIn v '' E
  a.separated ∧ Lift H (localCoord a.F) a.α ∧
    Y = radialPath K .bare v h ∧ properShape K .bare v h Z ∧ Z.occupiedAt v X ∧
    agreesNear (a.field K g) h V ∧
    ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1,
      let A := (Z s).part 0 t
      A.exposedTip →
        ∀ b, A.coverRead (dual K) v (centeredOut (dual K) (a.field K g)) b ↔
             A.coverRead (dual K) v (centeredOut (dual K) h) b

def lateComparison (K : ℝ) (w : Word) (u : ℂ) (G : ℚ → HField → HField) :=
  let P := w.field K
  let D := fun g => fusedAt K w g u
  (∀ q : ℚ, let t := (q : ℝ).toNNReal
            let Q := P.restrict {g | (D g).clearCut t}
            Conditional Q (fun g => (D g).r.past t) (G q)
              (fun _ J => Equivalent J (Word.bare.field K))) ∧
    ∀ᵐ g ∂P,
      let d := D g
      ∃ t < d.time, ∀ q : ℚ,
        let s := (q : ℝ).toNNReal
        t < s → d.clearCut s → (d.midCut s).plainMatch K g (G q g)

/-- 61.3. One comparison chosen in advance per rational time.
The eventual agreement is on the whole remaining range in the
cut coordinates, through both sides of the fusion landing. -/
theorem n61_3 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    ∃ G, lateComparison K w u G := by
  sorry

end IGBlueprint
