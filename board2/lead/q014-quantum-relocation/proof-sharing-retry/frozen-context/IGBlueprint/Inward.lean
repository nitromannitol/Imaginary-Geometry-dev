import IGBlueprint.S34Arc
import IGBlueprint.S04Path

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! An inward chain in coordinates with target zero.
p denotes its signed *exterior* Seed after inversion. Thus the original
unsigned insertion has coefficients -p.a,-p.b and the ordinary χ is
-p.σ. Disk fields are recorded with both singularities removed. -/

def inwardSeed (K r b : ℝ) : Seed := ⟨K,r/lam K-2,b⟩
def Seed.P (p : Seed) := period (dual p.q)

def deletedPlane := win (({0} : Set ℂ)ᶜ)

def inversionPair (p : Seed) (h k : PlaneField) :=
  NegSobolev (1/8) k ∧
  restrictField deletedPlane k =
    pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-h)

/-- At zero use the unique extension with mild negative Sobolev
regularity. Off zero the two signed arguments cancel exactly. -/
def invertedField (p : Seed) (h : WPField p.r) :=
  reduceField p.r (Classical.epsilon (inversionPair p h.rep))

def normalizedDisk (A : Window) (s : ℝ) (F : SphereMap) :=
  IsUniformization F disc (onSphere A) ∧ F (pt 0) = pt 0 ∧
    deriv (localCoord F) 0 = (Real.exp (-s) : ℂ)

structure Inward where
  I : Set ℝ
  η : ℝ → ℂ
  A : ℝ → ℝ
  U : ℝ → Window
  w : ℝ → ℝ
  v : ℝ → ℝ
deriving Inhabited

namespace Inward

def survivor (e : Inward) (t : ℝ) := points (e.U (e.A t))

def f (e : Inward) (s : ℝ) := Classical.epsilon (normalizedDisk (e.U s) s)

def future (e : Inward) (s : ℝ) (i : ℤ) : Radial :=
  ⟨fun t => e.w (s+t) + i*fullTurn,
   fun j t => if j = 0 then e.v (s+t) + i*fullTurn else 0,⊤⟩

def word (e : Inward) (p : Seed) (s : ℝ) (i : ℤ) :=
  CircleWord.reciprocal (e.w s + i*fullTurn) (e.v s + i*fullTurn) p.ρ

def physical (e : Inward) :=
  IsOpen e.I ∧ (∀ t ∈ e.I, Iic t ⊆ e.I) ∧
  ContinuousOn e.η e.I ∧ Tendsto (pt ∘ e.η) atBot (𝓝 pole) ∧
  ContinuousOn e.A e.I ∧ MonotoneOn e.A e.I ∧ e.A '' e.I = univ ∧
  ∀ t ∈ e.I, e.η t ≠ 0 ∧
    e.survivor t = connectedComponentIn (e.η '' Iic t)ᶜ 0

def chain (e : Inward) :=
  e.physical ∧ separatorODE univ e.w e.v ∧ LocallyBoundedVariationOn e.v univ ∧
  (∀ s, normalizedDisk (e.U s) s (e.f s)) ∧
  ∀ s t, s < t → ∀ z ∈ D,
    localCoord (e.f t) z = localCoord (e.f s) ((e.future s 0).inv (t-s).toNNReal z)

def record (e : Inward) (t : ℝ) :=
  let s := e.A t
  let a := e.w s - fracTurn (e.w s)
  (e.η ∘ min t,e.A ∘ min t,e.U ∘ min s,
    (fun r => e.w (min s r)-a),fun r => e.v (min s r)-a)

def visit (e : Inward) (z : ℂ) := sInf {t ∈ e.I | e.η t = z}
def occurs (e : Inward) (z : ℂ) := IsLeast {t ∈ e.I | e.η t = z} (e.visit z)
def level (e : Inward) (z : ℂ) := e.A (e.visit z)

def diskField (e : Inward) (p : Seed) (s : ℝ) (h : PlaneField) :=
  let F := localCoord (e.f s)
  let l := logRatio D F (-s)
  let d := logDeriv D F (-s)
  pullAdd dWin F (fun u => p.a*(l u).im + p.b*(l u).re - p.σ*(d u).im) (-h)

/-- No assumption about the incoming field or its law in 'inverts'. -/
def inverts (e : Inward) (x : PlaneRay) :=
  x.normalized ∧ (∃ i : ℤ, ∀ s, x.U s = -e.w s+i*fullTurn ∧ x.X s = e.w s-e.v s) ∧
    ∀ s, ∀ z ∈ D, invert (x.inv s (pt z)) = e.f s (pt z)

def increasingAt (e : Inward) (t : ℝ) :=
  t ∈ e.I ∧ ¬∃ u ∈ e.I, ∃ v ∈ e.I, u < t ∧ t < v ∧ e.A u = e.A v

def projects (e : Inward) (x : PlaneRay) :=
  e.inverts x ∧ ∀ t, e.increasingAt t → invert (pt (e.η t)) = pt (x.η (e.A t))

end Inward

end IGBlueprint
