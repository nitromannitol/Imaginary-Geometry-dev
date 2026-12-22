import IGBlueprint.S48BlockData
import IGBlueprint.S29Support

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Preclosing cuts in a Jordan half-plane chart. A is just the
observed prefix, with no normalization from the unobserved tail.
Use HalfPath on [0,1] to compute all hull data at time 1. -/

def Curve.halfCut (A : Curve) : HalfPath := ⟨fun t => value (A.run t)⟩
def Curve.endImage (A : Curve) (s : Side) := A.halfCut.edge s 1
def Curve.hydroChart (A : Curve) := A.halfCut.f 1

def Curve.hydroField (A : Curve) (K : ℝ) (g : HField) :=
  let f := localCoord A.hydroChart
  coordField hWin f (fun z => -A.halfCut.argDeriv 1 (f z)) (chi K) g

def Curve.swept (A : Curve) (g : HField) : Patch :=
  let O := win (H \ closure (A.halfCut.exterior 1))
  ⟨O,restrictField O g⟩

def Curve.byLabel (a : Curve) (q : ℂ) := a.through {pt q}

def markedAt (G : HGraph) (P : Measure HField) (q : ℂ) :=
  P.restrict {g | (G g).firstTime {pt q} < (G g).firstTime {pole}}

/-- Read the same real lift on all of [L,R]. The order of
the two heights is for the unsigned field. -/
def twoNewBanks (K L R W : ℝ) (n : ℤ) : Steps :=
  let v := (1+crit K)*lam K
  ⟨fun x => if x < L then v else if R < x then -v else
    (if x < W then lam K else -lam K) + n * period (dual K),{L,W,R}⟩

def Curve.imageArc (A : Curve) (x y : ℝ) := (linePiece x y).map A.hydroChart

/-- Test a directed ordinary subarc through its actual embedding
in a dense ordinary passage. Matching to an old bank is tested
with the original color, also in intervals on the real line. -/
def Curve.colorOn (A : Curve) (K W : ℝ) (g : HField) (z : SeedList) (s : Side) :=
  let k := dual K
  let b := (criticalPair K).unsigned K
  ∀ x y : ℝ, x ∈ uIcc W (A.endImage s) → y ∈ uIcc W (A.endImage s) →
    0 < s.sign*(y-x) →
    let a := A.imageArc x y
    (a.trace ⊆ frontier half → a.trace ⊆ closure s.physicalRay) ∧
    (a.trace ⊆ half → ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo p 1,
      ∃ i n, let Y := halfRay k s.θ b (z i) (-g)
             ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1,
               (Ray.geometry hWin (z i) Y n).part r t = a.part p q)

def markedLower (K : ℝ) (z : SeedList) (q : ℂ) :=
  let P := markedAt (pairedFill K) ((criticalPair K).field K) q
  let A := fun g => (pairedFill K g).byLabel q
  let F := fun g => -(A g).hydroField K g
  let B := fun g => (A g,(A g).swept g)
  ∃ (W : HField → ℝ) (n : HField → ℤ),
    let R := fun g => ((A g).endImage .left,(A g).endImage .right,W g,n g)
    let Q := fun t : ℝ × ℝ × ℝ × ℤ =>
      (twoNewBanks K t.1 t.2.1 t.2.2.1 t.2.2.2).law
    Recovers P A R ∧
    (∀ᵐ g ∂P, let a := A g
              a.halfCut.hydro 1 (a.halfCut.cap 1) a.hydroChart ∧
              W g ∈ Icc (a.endImage .left) (a.endImage .right) ∧
              ∀ s, a.colorOn K (W g) g z s) ∧
    Given P (fun g => (A g,R g)) F (Q ∘ Prod.snd) ∧
    Given P (fun g => (B g,R g)) F (Q ∘ Prod.snd) ∧
    ProjectionTest P (readSigma P B) id ((criticalPair K).mean K)
      (fun g => (A g).halfCut.exterior 1)

end IGBlueprint
