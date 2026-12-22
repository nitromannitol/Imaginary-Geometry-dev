import IGBlueprint.RegularStarts
import IGBlueprint.S41CollisionData
import IGBlueprint.S42OccupiedData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Regular starts in the logarithm of the punctured plane. Record
directed arcs and their real bank readings in a fixed section. Do
not record an auxiliary speed of the off-pole continuation. -/

namespace OffRay

def liftedPart (a : OffRay) (t : ℝ) :=
  Curve.ofFun fun v => pt (a.u (t*v))

def size (a : OffRay) (t : ℝ) := Curve.clock (a.liftedPart t).rep 1

def sample (a : OffRay) (q : ℚ) :=
  if ∃ t : ℝ, 0 ≤ t ∧ a.size t = q then
    some (a.liftedPart (sInf {t | 0 ≤ t ∧ a.size t = q}))
  else none

def toInfinity (a : OffRay) := Tendsto (Complex.re ∘ a.u) atTop atTop

def packedArc (a : OffRay) :=
  Curve.ofFun fun t => if t < 1 then packed (a.u (t/(1-t))) else pt 1

def physical (a : OffRay) := a.packedArc.map expPacked

def translated (a : OffRay) (n : ℤ) : OffRay := ⟨deck n ∘ a.u⟩

end OffRay

/-- Place a simple finite lifted subarc on the two real rays.
Fix scale by the preimage of infinity. Restrict to collars on
which even the exponential projection is injective. -/
def Curve.slitChart (c : Curve) :=
  Classical.epsilon fun f : SphereMap =>
    Extended f half c.traceᶜ ∧ f (pt 0) = c.start ∧ f pole = c.finish ∧
      ∃ z ∈ H, ‖z‖ = 1 ∧ f (pt z) = pole

def Curve.bankMark (c : Curve) (p : Seed) (h : PlaneField) (x r : ℚ) : Option ℝ :=
  let f := fun z => localCoord c.slitChart (z + (x : ℝ))
  let K := closure (halfDisk r)
  let a := r/2*Complex.I
  if c.Simple ∧ pole ∉ c.trace ∧ 0 < r ∧ r < |x| ∧
      (∀ z ∈ K, c.slitChart (pt (z+(x : ℝ))) ≠ pole) ∧
      InjOn (Complex.exp ∘ f) K then
    let α := Classical.epsilon fun g => Lift (halfDisk r) f g ∧ g a = (deriv f a).arg
    let b := pullAdd (hCap r) (Complex.exp ∘ f)
      (fun z => -(p.A+p.σ)*(f z).im-p.b*(f z).re-p.σ*α z) h
    let y := fun n => b (bankTest (hCap r) (bumpIn (Ioo (-(r:ℝ)/2) (r/2))) n)
    if ∃ m, Tendsto y atTop (𝓝 m) then some (limUnder atTop y) else none
  else none

abbrev RegularMark := (ℚ → Option Curve) × (ℚ → ℚ → ℚ → ℚ → Option ℝ)
abbrev RegularPair := RegularMark × RegularMark

def OffRay.mark (a : OffRay) (p : Seed) (h : PlaneField) : RegularMark :=
  (a.sample, fun u v x r =>
    if u < v then do
      let c ← a.sample u
      let d ← a.sample v
      (d.after c).bankMark p h x r
    else none)

def heightFrom (p : Seed) (h : PlaneField) :=
  let g := (reduceField p.r h).rep
  Classical.epsilon fun j : ℤ => h = shift g (j*p.r)

/-- An integer change of real section is compensated by a deck
translation of the logarithm. The local graphs only see mod P. -/
def regularStart (p : Seed) (h : PlaneField) (u : ℂ) (v : ℝ) :=
  let j := heightFrom p h
  let F := offGraph (.plane p.r) p (deck (-j) u) v
  (F (reduceField p.r h).rep).translated j

def regularArms (p : Seed) (h : PlaneField) (u : ℂ) :=
  (regularStart p h u (period p.q/4),regularStart p h u (3*period p.q/4))

def regularPair (p : Seed) (h : PlaneField) (u : ℂ) : RegularPair :=
  let a := regularArms p h u
  (a.1.mark p h,a.2.mark p h)

end IGBlueprint
