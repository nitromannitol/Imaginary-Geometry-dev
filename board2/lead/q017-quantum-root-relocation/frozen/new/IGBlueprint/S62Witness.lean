import IGBlueprint.S62Terminal
import IGBlueprint.S62Chords

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- A positive terminal and initial part form one ordinary
passage. In particular a hit on one bank followed by a new
launch on the other has not lost a side at the splice. -/
def throughJoint (A B Y : Curve) :=
  A.finish = B.start ∧
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
      ((A.part t 1).join (B.part 0 v)).subarc Y

namespace Arrival

def probe (a : Arrival) (s : Side) (b y : ℝ) :=
  let c := a.cornerShift s - s.sign*b
  a.b.line a.k y (a.θ+c/chi a.k) a.h

def witness (a : Arrival) (s : Side) (b : ℝ) (A B : Curve) :=
  ∀ ε > 0, ∃ y : ℚ, s.sign*(a.x-y) ∈ Ioo 0 ε ∧ (y : ℝ) ∉ a.b.changes ∧
    throughJoint A B (a.probe s b y)

def throughCopies (a : Arrival) :=
  ∀ j, 1 ≤ j → j ≤ a.turns →
    let b := j*period a.k
    let e := a.forwardWeight a.chosen
    e-b/lam a.k ∈ Ioo (-2) (avoid a.k) ∧
    a.chosen.sign*a.cornerShift a.chosen-b = a.tilt j ∧
    a.witness a.chosen b (a.copy (j-1)) (a.copy j) ∧
    (j = a.turns → a.cornerShift a.chosen-a.chosen.sign*b = 0)

/-- Normalized to east as in 62.5. In a cap about -r the
genuine interval is on the left. At zero it is on the right.
Q is a list of physical probes available given the stem. -/
def fitsJoint (a : Arrival) (s : Side) (b r : ℝ) (A B : HeldStage)
    (F G : EndChart) (Q : ℕ → ℝ) :=
  let g := a.forwardWeight s-b/lam a.k
  let h := shift (a.viewed s) (s.sign*a.cornerShift s-b)
  let y := -a.width
  a.regularHit ∧ a.jumpLaw ∧ 0 < b ∧ -2 < g ∧
    terminalWeights A .right g (b/lam a.k-2) ∧ A.X.life = ⊤ ∧
    B.w.cum .right 0 = g ∧ B.w.cum .left 0 = b/lam a.k ∧
    F.sector r .left pole ∧ G.sector r .right (pt 0) ∧
    F.pull a.k r A.h = moveField (hCap r) y 0 h ∧
    G.pull a.k r B.h = restrictField (hCap r) h ∧
    Ioo 0 r ⊆ closure {x | F.available A .left r x ∧
      a.place s (realPt (y-x)) ∈ realPt '' range Q}

def localWitness (a : Arrival) (s : Side) (b r : ℝ) (A B : HeldStage)
    (F G : EndChart) :=
  ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
    let X := A.X.path.part t 1
    let Y := B.X.path.part 0 v
    F.carries A r X ∧ G.carries B r Y ∧
    a.witness s b (X.map (a.place s ∘ translate (-a.width) ∘ F.inv r))
      (Y.map (a.place s ∘ G.inv r))

end Arrival

def continuationRule (k : ℝ) :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (d : Steps) (z : ℂ) (θ b : ℝ)
    (h : Ω → HField) (A B : Ω → HeldStage) (Q : Ω → ℕ → ℝ) (s : Side),
    let a := fun x => (⟨k,θ,d,z,h x⟩ : Arrival)
    IsProbabilityMeasure P → d.valid → z ∈ H → HasLawOn P h d.law →
    heldLaw k P A → heldLaw k P B → Recovers P (Arrival.record ∘ a) Q →
    ∀ᵐ x ∂P, ∀ r F G, (a x).fitsJoint s b r (A x) (B x) F G (Q x) →
      (a x).localWitness s b r (A x) (B x) F G

/-- 62.6. In the first clause s can have either sign and
the remote intervals of the held incoming stage can be illegal.
The second specializes to the successive copies, including the
last joint with zero shift in the original field. -/
theorem n62_6 (K : ℝ) (hK : narrow K) :
    continuationRule (dual K) ∧
    ∀ w : Word, w.returnRange K → ∀ u ∈ H, ∀ θ ∈ Icc (π/2) (3*π/2),
      ∀ᵐ g ∂w.field K, let a := outwardArrival K w u θ g
                     a.regularHit → a.throughCopies := by
  sorry

end IGBlueprint
