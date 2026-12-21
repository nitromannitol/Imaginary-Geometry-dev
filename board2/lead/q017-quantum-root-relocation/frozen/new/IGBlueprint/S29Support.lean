import IGBlueprint.Fields

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Preterminal time is [0,∞) in any original continuous clock,
before dividing out intervals of constant capacity. -/

structure HalfPath where
  η : ℝ≥0 → ℂ
deriving Inhabited

namespace HalfPath

instance : MeasurableSpace HalfPath := observed fun a : HalfPath =>
  (a.η, decide (Continuous a.η))

def valid (a : HalfPath) :=
  Continuous a.η ∧ a.η 0 = 0 ∧ (∀ t, 0 ≤ (a.η t).im) ∧
  Tendsto (pt ∘ a.η) atTop (𝓝 pole) ∧ Dense (a.η ⁻¹' H)

def track (a : HalfPath) (t : ℝ≥0) := a.η '' Icc 0 t

def exterior (a : HalfPath) (t : ℝ≥0) : Set ℂ :=
  H \ Classical.epsilon (fun K => InteractingSLE.IsFilling K (a.track t))

def hydro (a : HalfPath) (t c : ℝ≥0) (f : SphereMap) :=
  Extended f half (pt '' a.exterior t) ∧ f pole = pole ∧
  Tendsto (fun z => z * (z - localCoord f z)) (cocompact ℂ ⊓ 𝓟 H) (𝓝 (2*(c : ℂ)))

/-- Half of the half-plane capacity. f is the inverse of g. -/
def data (a : HalfPath) (t : ℝ≥0) :=
  Classical.epsilon fun p : ℝ≥0 × SphereMap => a.hydro t p.1 p.2

def cap (a : HalfPath) (t : ℝ≥0) := (a.data t).1
def f (a : HalfPath) (t : ℝ≥0) := (a.data t).2
def g (a : HalfPath) (t : ℝ≥0) := localCoord (InverseOn (a.f t) half)

def argDeriv (a : HalfPath) (t : ℝ≥0) :=
  Classical.epsilon fun h => Lift (a.exterior t) (a.g t) h ∧
    Tendsto h (cocompact ℂ ⊓ 𝓟 (a.exterior t)) (𝓝 0)

/-- Outermost swallowed point in units of distance on side s. -/
def extent (a : HalfPath) (s : Side) (t : ℝ≥0) :=
  sSup {r : ℝ | 0 ≤ r ∧ ((s.sign*r : ℝ) : ℂ) ∈ a.track t}

def survivingImage (a : HalfPath) (t : ℝ≥0) (x : ℝ) :=
  (limUnder (𝓝[a.exterior t] (x : ℂ)) (a.g t)).re

def edge (a : HalfPath) (s : Side) (t : ℝ≥0) :=
  limUnder (𝓝[>] (a.extent s t)) (fun r => a.survivingImage t (s.sign*r))

/-- The mark x is signed. At zero its side still matters. -/
def mark (a : HalfPath) (s : Side) (x : ℝ) (t : ℝ≥0) :=
  if |x| ≤ a.extent s t then a.edge s t else a.survivingImage t x

def capContinuous (a : HalfPath) (b : ℝ≥0 → ℝ) :=
  ∃ c : ℝ≥0 → ℝ, ContinuousOn c (range a.cap) ∧ b = c ∘ a.cap

def driven (a : HalfPath) (W : ℝ≥0 → ℝ) :=
  W 0 = 0 ∧ a.capContinuous W ∧
  ∃ w : ℝ≥0 → ℝ, W = w ∘ a.cap ∧
    ∀ t, a.exterior t = H \ QuantumZipper.fwdHull (fun t : ℝ => w t.toNNReal) (a.cap t)

def active (a : HalfPath) (t : ℝ≥0) :=
  ¬ ∃ u v, u < t ∧ t < v ∧ a.cap u = a.cap v

def collapse (a : HalfPath) (b : Stage) :=
  b.life = ⊤ ∧ Tendsto a.cap atTop atTop ∧
  (∀ t, a.exterior t = H \ b.toDrive.hull (a.cap t)) ∧
  ∀ t, a.active t → a.η t = b.η (a.cap t)

end HalfPath

/-- 29.3. Mark monotonicity uses outward coordinates on either side. -/
theorem n29_3 (a : HalfPath) (ha : a.valid) :
    (∀ t, a.hydro t (a.cap t) (a.f t)) ∧ a.cap 0 = 0 ∧
    Continuous a.cap ∧ Monotone a.cap ∧
    (∀ t u, a.cap t = a.cap u → a.exterior t = a.exterior u) ∧
    (∀ s, a.edge s 0 = 0 ∧ a.capContinuous (a.edge s) ∧
      Monotone (fun t => s.sign*a.edge s t) ∧
      ∀ x, 0 ≤ s.sign*x → a.mark s x 0 = x ∧ a.capContinuous (a.mark s x) ∧
        Monotone (fun t => s.sign*a.mark s x t)) ∧
    (∀ t, 0 < a.cap t → a.edge .left t < a.edge .right t) ∧
    (Function.Injective a.η → StrictMono a.cap ∧ ∃ W, a.driven W) := by
  sorry

end IGBlueprint
