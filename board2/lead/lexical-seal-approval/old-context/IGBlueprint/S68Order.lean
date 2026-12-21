import IGBlueprint.LowStops
import IGBlueprint.S64Cell

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def WitnessStops (d : TargetFrame) (u : ℂ) (C : Chamber) (D₀ : RoundCell) :=
  let q := d.relative D₀ u
  let F := d.toCell D₀
  let h := d.gapField D₀
  let P := d.entered C
  let e := d.p
  ∀ s : Side,
    let A := stoppedArm d.K (D₀.b.innerWord d.K) q h s
    let B := stoppedArm d.K d.w u d.g s
    let Y := d.ambient s
    let S := {x : ℝ | realPt x ∈ P.trace ∧
      if s = .right then max 0 e < x else x < min 0 e}
    ∃ p ∈ S, (if s = .right then IsLeast S p else IsGreatest S p) ∧
      B.finish = realPt p ∧
      ∃ T : Curve, T.subarc Y ∧ B = (A.map F).join T

/-- 68.1. The cut in the child's intrinsic coordinates is
carried back before following the original boundary chord. -/
theorem n68_1 (K : ℝ) (w : Word) (u : ℂ) (e : Sph)
    (hK : narrow K) (hw : w.stoppedProfile K) (hu : u ∈ H)
    (he : e ∈ frontier half) :
    ∀ᵐ g ∂w.field K, ∀ C D₀,
      let d : TargetFrame := ⟨K,w,e,g⟩
      (fusedAt K w g u).witness e → d.surrounds C u → d.reduces u C D₀ →
        WitnessStops d u C D₀ := by
  sorry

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
            (if s = .right then pt '' V ⊆ C else pt '' W ⊆ C)

/-- 68.2. The jump is to the earlier side in the signed
lower-followed-by-reversed-upper index. -/
theorem n68_2 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.stoppedProfile K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, regularFlanks K w u g := by
  sorry

def stoppedCode (K : ℝ) (w : Word) (z : SeedList) (g : HField) :=
  fun i (s : Side) => stoppedArm K w (z i) g s

def stoppedFilling (K : ℝ) (w : Word) (G : HGraph) :=
  jordanFilling K w G ∧
  ∀ z, inHalf z → ∀ᵐ g ∂w.field K, ∀ i j,
    i ≠ j → ((G g).visitOrder z i j ↔ stoppedPrecedes K w g (z i) (z j))

/-- 68.3. The normalized half-plane statement includes the
transport to all bounded Jordan charts in jordanFilling. -/
theorem n68_3 (K : ℝ) (w : Word) (hK : narrow K) (hw : w.stoppedProfile K) :
    stoppedFilling K w (treeFill K w) ∧
    (∀ G, stoppedFilling K w G → G =ᵐ[w.field K] treeFill K w) ∧
    HasLawOn (w.field K) (exchangeSigned K) ((w.complement K).field K) ∧
    ∀ᵐ g ∂w.field K,
      ((treeFill K w g).rev.map exchange) =
        treeFill K (w.complement K) (exchangeSigned K g) := by
  sorry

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

/-- 68.4. Test the winding on the boundary of the product
of disjoint parameter intervals in a physical Jordan chart. -/
theorem n68_4 (K : ℝ) (w : Word) (G : HGraph) (hK : 4 < K)
    (hG : jordanFilling K w G) :
    ∀ U a b f, Bornology.IsBounded (points U) → StripChart f (onSphere U) a b →
      ∀ᵐ g ∂w.field K, noRectangleCrossing ((G g).map f) ∧ noCrossingIntervals (G g) f := by
  sorry

end IGBlueprint
