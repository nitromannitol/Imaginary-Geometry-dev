import IGBlueprint.ContourCells
import IGBlueprint.S32WallsData
import IGBlueprint.S34CellsData
import IGBlueprint.Lib.N34_3_Center

/-! Objects of the noise step of node 34.3 (card 14): the two marked rays and
their conic pair, the chord in the full slit lens of the first, the pockets of
the chord and the hypotheses shared by the pieces. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

/-! ## The objects -/

/-- The seed of the ordinary flow. -/
def fp (k : ℝ) := Seed.flow k 0 0

/-- The scaled lens of the whole complement of the grounded ray `a`. -/
def fullLens (k : ℝ) (a : Ray) : Lens :=
  Classical.epsilon fun f : Lens => f.based (fp k) (π/2) a ∧ f.scaled

/-- The second ray read in the full slit lens of the first. -/
def chordOf (k : ℝ) (a b : Ray) : Curve := (fullLens k a).transit (fp k) (3*π/2) b

/-- The field read in the full slit lens of the first ray. -/
def fullField (k : ℝ) (a : Ray) (s : PlaneField) : HField :=
  (fullLens k a).field (fp k) (3*π/2) s

variable {Ω : Type} [MeasurableSpace Ω]

def rayA (γ : Ω → Fin 2 → Ray) (x : Ω) : Ray := (γ x 0).ground

def rayB (γ : Ω → Fin 2 → Ray) (x : Ω) : Ray := (γ x 0).companion (γ x 1)

def fieldS (k : ℝ) (γ : Ω → Fin 2 → Ray) (H : Ω → PlaneField) (x : Ω) : PlaneField :=
  (γ x 0).groundField (fp k) (H x)

def chordT (k : ℝ) (γ : Ω → Fin 2 → Ray) (x : Ω) : Curve := chordOf k (rayA γ x) (rayB γ x)

def fieldG (k : ℝ) (γ : Ω → Fin 2 → Ray) (H : Ω → PlaneField) (x : Ω) : HField :=
  fullField k (rayA γ x) (fieldS k γ H x)

/-- A measurable choice of the two pockets of the chord. The normalisation of the
chart may depend on the first ray. -/
def Selection (P : Measure Ω) (k : ℝ) (γ : Ω → Fin 2 → Ray)
    (q : Side → Ray × Curve → Pocket) : Prop :=
  (∀ e, Measurable (q e)) ∧ ∀ᵐ x ∂P, ∀ e,
    (q e (rayA γ x, chordT k γ x)).ofChord (chordT k γ x) ∧
      (q e (rayA γ x, chordT k γ x)).side = e

def pocketV (k : ℝ) (γ : Ω → Fin 2 → Ray) (H : Ω → PlaneField)
    (q : Side → Ray × Curve → Pocket) (e : Side) (x : Ω) : HField :=
  (q e (rayA γ x, chordT k γ x)).inPocket k (fieldG k γ H x)

/-- The boundary heights of the left pocket: the negative real bank of the slit
chart, then the left flank of the chord. -/
def leftPocketSteps (k : ℝ) : Steps :=
  ⟨fun x => if x < 0 then -lam k*(1-k/2) else -lam k, {0}⟩

/-- The sample: the two marked rays and their conic pair from `Center`. -/
structure Sample (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) : Prop where
  hk : 0 < k
  hu : k ≤ 2
  hp : IsProbabilityMeasure P
  hl : ordinarySample P (.plane (period k)) k z (π/2) h L
  hr : ordinarySample P (.plane (period k)) k z (-π/2) h R
  hc : conicPair (fp k) P ![π/2,3*π/2] H γ
  hae : ∀ᵐ x ∂P, (γ x 0).ground = (L x).ground ∧
    (γ x 0).companion (γ x 1) = ((L x).companion (R x)).addIndex 1 ∧
    (γ x 0).groundField (fp k) (H x) = moveField ⊤ z 0 (wallSection k L h x)
  hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z

/-- The event that `w` lies in the right open side. -/
def rightEvent (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (w : ℂ) : Measure Ω :=
  P.restrict {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)}

/-- The disk lens of the walls at `w`. -/
def rightLens (k : ℝ) (z w : ℂ) (L R : Ω → Ray) (x : Ω) : Lens :=
  diskAt k (wallData L R x) .right (w-z)

end IGBlueprint.Lib.N34_3

end
