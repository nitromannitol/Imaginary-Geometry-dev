import IGBlueprint.PreSlit
import IGBlueprint.S36Jordan

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! One closing mark in radial coordinates. The driver has a
real lift W. Use the force lift V in [W,W+2π]. A zero mass,
in particular at K = 6, still carries this mark. -/

structure OneCut where
  u : ℂ
  r : Radial
  index : ℕ
  t : ℝ≥0

namespace OneCut

def W (a : OneCut) := a.r.W a.t
def V (a : OneCut) := a.r.V a.index a.t
def gap (a : OneCut) := a.V - a.W
def separated (a : OneCut) := a.gap ∈ Ioo 0 fullTurn

/-- The target has modulus one in the new half-plane.
The ordered accesses at zero and infinity are the driver and force. -/
def v (a : OneCut) := cis ((fullTurn-a.gap)/2)
def F (a : OneCut) := atInfinity (fun z => cis a.V*z) ∘ roundIn a.v
def f (a : OneCut) := diskToHalf a.u ∘ atInfinity (a.r.inv a.t) ∘ a.F
def U (a : OneCut) := diskToHalf a.u '' (pt '' a.r.dom a.t)

def α (a : OneCut) (z : ℂ) :=
  a.V-fullTurn-π/2 + 2*(1-localCoord (roundIn a.v) z).arg

def field (a : OneCut) (K : ℝ) (g : HField) :=
  let h := a.r.rechart 0 (chi K) 0 a.t (diskTargetField K a.u g)
  coordField hWin (localCoord a.F) a.α (chi K) h

def resolves (a : OneCut) (K : ℝ) (g : HField) (X : Curve) :=
  a.separated ∧ a.F (pt 0) = cpt a.W ∧ a.F pole = cpt a.V ∧
    Lift H (localCoord a.F) a.α ∧ Extended a.f half a.U ∧
    a.f (pt a.v) = pt a.u ∧ X.singleBlock a.U ∧
    X.inBlock a.U = (plainFill K (a.field K g)).map a.f

end OneCut

def oneMark (r : Radial) (i : ℕ) (t : ℝ≥0) :=
  fun s => (r.W (min t s),r.V i (min t s))

def radialStop (P : Measure HField) (r : HField → Radial) (i : ℕ) (T : HField → ℝ≥0) :=
  AEMeasurable T P ∧ ∀ t s, t < s →
    Known P (observed (fun g => oneMark (r g) i s)) {g | T g ≤ t}

def remainingPlain (K : ℝ) (w : Word) (u : ℂ) (i : ℕ) (T : HField → ℝ≥0) (G : HGraph) :=
  let r := radialTarget K w u
  let c := fun g => (⟨u,r g,i,T g⟩ : OneCut)
  let P := (w.field K).restrict {g | (c g).separated}
  Given P (fun g => (T g,oneMark (r g) i (T g))) (fun g => (c g).field K g)
    (fun _ => Word.bare.field K) ∧
    ∀ᵐ g ∂P, (c g).resolves K g (G g)

/-- 49.1. In bare.circular the zero-opening, balancing and
zero-closing labels are numbered 0,1,2. The conclusion is
restricted to separated samples of a finite augmented stop. -/
theorem n49_1 (K : ℝ) (u : ℂ) (T : HField → ℝ≥0)
    (hK : narrow K) (hu : u ∈ H)
    (ht : radialStop (Word.bare.field K) (radialTarget K .bare u) 1 T) :
    remainingPlain K .bare u 1 T (plainFill K) := by
  sorry

end IGBlueprint
