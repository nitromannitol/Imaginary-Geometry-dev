import IGBlueprint.S29LiftsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Off-pole paths carry a continuous logarithm from their regular
start. Time zero is the launch and [0,∞) a preterminal clock. -/

def ratPoint (z : ℂ) := ∃ x y : ℚ, z = (x : ℂ) + (y : ℂ)*Complex.I

structure TravelDisk where
  z : ℂ
  r : ℝ

namespace TravelDisk

def inside (d : TravelDisk) := ballWin d.z d.r
def collar (d : TravelDisk) := ballWin d.z (2*d.r)
def outer (d : TravelDisk) := ballWin d.z (3*d.r)

def allowed (d : TravelDisk) (U : Window) :=
  0 < d.r ∧ ratPoint d.z ∧ (∃ q : ℚ, d.r = q) ∧
    closure (points d.outer) ⊆ points U \ {0}

/-- A fixed Borel version, in centered coordinates, of the ordinary
graph from w to first exit of the travel disk. -/
def graph (d : TravelDisk) (k : ℝ) (w : ℂ) :=
  let p := Seed.flow k 0 0
  let V := around d.inside w
  let O := around d.collar w
  let U := around d.outer w
  Classical.epsilon fun G : ModField O p.r → Curve =>
    Measurable G ∧ ∀ᵐ x ∂exitJoint p (fun _ => 0) V U,
      G (reduceField p.r (restrictField O x.2)) = x.1.exitPath V

def read {U : Window} (d : TravelDisk) (p : Seed) (w : ℂ) (v : ℝ) (l : Sheet) (h : Fld U) :=
  let g := moveField (around d.collar w) w v (l.field d.collar p h)
  (d.graph p.q w (reduceField (Seed.flow p.q 0 0).r g)).map (translate w)

end TravelDisk

structure OffRay where
  u : ℝ → ℂ
deriving Inhabited

namespace OffRay

instance : MeasurableSpace OffRay := observed fun a : OffRay => (a.u,decide (Continuous a.u))

def pos (a : OffRay) := Complex.exp ∘ a.u

def passage (a : OffRay) : Passage :=
  let f := a.pos
  let g := Classical.epsilon fun g => ∀ s : ℝ, 0 < s →
    ∃ r : ℝ, 0 < r ∧ r < s ∧ liftedSecants (Icc (s-r) (s+r)) f g
  ⟨Ioi 0, f, g, 0⟩

def piece (a : OffRay) := a.passage.piece
def front (a : OffRay) (s : ℝ) := a.piece 0 s

def same (a b : OffRay) :=
  a.front '' Ici 0 = b.front '' Ici 0

def startsTogether (a b : OffRay) :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ a.front s = b.front t

def maximal (a : OffRay) (U : Window) (u : ℂ) :=
  Continuous a.u ∧ (∀ t ≤ 0, a.u t = u) ∧ range a.pos ⊆ points U \ {0} ∧
  (∀ s : ℝ, 0 < s → a.passage.localArc s) ∧
  ∀ z ∈ points U \ {0}, ¬Tendsto a.pos atTop (𝓝 z)

def continuation {U : Window} (a : OffRay) (p : Seed) (u : ℂ) (v : ℝ) (h : Fld U) :=
  let w := Complex.exp u
  a.maximal U u ∧
  (∀ d : TravelDisk, d.allowed U → w ∈ points d.inside →
    ∀ l : Sheet, l.z = 0 → l.«over» d.collar → l.log w = u →
      ∃ t > 0, a.front t = d.read p w v l h) ∧
  ∀ t > 0, ∃ (d : TravelDisk) (l : Sheet) (z : ℂ),
    d.allowed U ∧ ratPoint z ∧ z ∈ points d.inside ∧ l.z = 0 ∧ l.«over» d.collar ∧
    ∃ s r i j, 0 < s ∧ s < t ∧ t < r ∧
      (∀ m ∈ Icc s r, a.pos m ∈ points d.inside ∧ l.log (a.pos m) = a.u m) ∧
      0 < i ∧ i < j ∧ j < 1 ∧ a.piece s r = (d.read p z v l h).part i j

end OffRay

def OffGraph (b : Background) (p : Seed) (u : ℂ) (v : ℝ) (F : Fld b.U → OffRay) :=
  Measurable F ∧ ∀ᵐ h ∂b.law,
    (F h).continuation p u v h ∧
      ∀ a : OffRay, a.continuation p u v h → (F h).same a

def offGraph (b : Background) (p : Seed) (u : ℂ) (v : ℝ) :=
  Classical.epsilon (OffGraph b p u v)

end IGBlueprint
