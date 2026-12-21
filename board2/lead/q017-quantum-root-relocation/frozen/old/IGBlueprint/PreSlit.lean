import IGBlueprint.BoundaryTips
import IGBlueprint.HalfRays

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Moving extremes and fresh cuts in §§47 and 69–71. The disk
has target zero and opening angle 2 arg u. Its reference field
is g in the inward half-plane, H in the outward half-plane. -/

def roundIn (u : ℂ) := InverseOn (diskToHalf u) (closure disc)
def roundOut (u : ℂ) := roundIn u ∘ exchange
def toOut (u : ℂ) := exchange ∘ diskToHalf u

def planarFill (A : Region) := (connectedComponentIn Aᶜ pole)ᶜ

/-- The two complements induce the very same equivalence relation
on the exterior points. Membership is included even for x = y. -/
def stableAway (A B O : Region) :=
  A \ O = B \ O ∧
  ∀ x ∉ O, ∀ y ∉ O,
    y ∈ connectedComponentIn Aᶜ x ↔ y ∈ connectedComponentIn Bᶜ x

namespace Radial

def allFused (r : Radial) (a : CircleWord) (t : ℝ≥0) :=
  r.fullFusion a t ∨ ∀ i : a.Idx, r.gap a i t = fullTurn

def beforeFusion (r : Radial) (a : CircleWord) (t : ℝ≥0) :=
  ∀ s ≤ t, ¬ r.allFused a s

def spanAt (r : Radial) (a : CircleWord) (t : ℝ≥0) :=
  Ioo (r.V 0 t) (r.V (a.data.length-1) t)

/-- Inverse characteristics on the cut circle have actual
boundary values, with analytic extensions to physical collars. -/
def untouched (r : Radial) (a : CircleWord) (t : ℝ≥0) :=
  (r.spanAt a t).Nonempty ∧
  (0 < t → r.V (a.data.length-1) t - r.V 0 t < fullTurn) ∧
  InjOn (r.inv t ∘ cis) (r.spanAt a t) ∧
  ∀ x ∈ r.spanAt a t,
    let z := cis x
    r.inv t z ∈ circle \ r.trace t ∧
    ∃ A ∈ 𝓝 z, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f A ∧
      InjOn f A ∧ EqOn f (r.inv t) (A ∩ closure D)

def arc (r : Radial) (t : ℝ≥0) :=
  Curve.ofFun fun v => pt (r.tip ((t:ℝ)*v).toNNReal)

def freshBall (r : Radial) (t : ℝ≥0) :=
  0 < t ∧ ∃ (z : ℂ) (δ : ℝ), 0 < δ ∧ Metric.closedBall z δ ⊆ D \ {0} ∧
    IsLeast {s | r.tip s ∈ Metric.closedBall z δ} t

def stableAt (r : Radial) (t : ℝ≥0) :=
  ∀ δ : ℝ, 0 < δ →
    let B := pt '' Metric.closedBall (r.tip t) δ
    ∀ᶠ s in 𝓝 t, let A := (r.arc t).trace
                  let F := (r.arc s).trace
                  stableAway A F B ∧
                  stableAway (A ∪ unitCircle) (F ∪ unitCircle) B ∧
                  planarFill A \ B = planarFill F \ B

end Radial

end IGBlueprint
