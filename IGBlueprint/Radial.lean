import IGBlueprint.Couplings

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Radial Loewner evolution in log conformal radius time.
The raw mark angles are real lifts used in the mean. Turn indices are
used only to put the labelled marks in cut order. Contacts at the two
ends of that order are separate tests, even at time zero. -/

abbrev Angle := ℝ≥0 → ℝ

structure CircleWord where
  w : ℝ
  data : List (ℝ × ℝ × ℤ)
deriving Inhabited

namespace CircleWord

instance : MeasurableSpace CircleWord := observed fun a : CircleWord => (a.w,a.data)

abbrev Idx (a : CircleWord) := Fin a.data.length
def v (a : CircleWord) (i : a.Idx) := (a.data.get i).1
def ρ (a : CircleWord) (i : a.Idx) := (a.data.get i).2.1
def turns (a : CircleWord) (i : a.Idx) := (a.data.get i).2.2
def offset (a : CircleWord) (i : a.Idx) := 2*π*(a.turns i : ℝ)
def gap (a : CircleWord) (i : a.Idx) := a.v i + a.offset i - a.w
def total (a : CircleWord) := ∑ i, a.ρ i

def ordered (a : CircleWord) :=
  Monotone a.gap ∧ ∀ i, a.gap i ∈ Icc 0 (2*π)

def atGap (a : CircleWord) (x : ℝ) :=
  ∑ i : a.Idx, if a.gap i = x then a.ρ i else 0

def killed (a : CircleWord) := a.atGap 0 ≤ -2 ∨ a.atGap (2*π) ≤ -2

def one (w v ρ : ℝ) : CircleWord := ⟨w,[(v,ρ,0)]⟩

/-- On inverting the exterior coordinates, the raw force v is at or
below the driver w. Its position in the cut order is v+2π. -/
def reciprocal (w v ρ : ℝ) : CircleWord := ⟨w,[(v,ρ,1)]⟩

end CircleWord

def radQ (z : ℂ) := (1+z)/(1-z)

def DiskSol (W : Angle) (t : ℝ≥0) (z : ℂ) (y : ℝ → ℂ) :=
  y 0 = z ∧ MapsTo y (Icc 0 (t : ℝ)) D ∧
    ∀ u ∈ Icc (0 : ℝ) t, HasDerivWithinAt y
      (y u * radQ (y u * cis (-W u.toNNReal))) (Icc 0 (t : ℝ)) u

def radialDomain (W : Angle) (t : ℝ≥0) := {z | ∃ y, DiskSol W t z y}

def radialMap (W : Angle) (t : ℝ≥0) (z : ℂ) :=
  (Classical.epsilon (DiskSol W t z)) t

/-- Values on the circle are limits from the disk, indexed by access. -/
def radialInv (W : Angle) (t : ℝ≥0) (v : ℂ) :=
  let f := fun y => Classical.epsilon fun z => z ∈ radialDomain W t ∧ radialMap W t z = y
  if v ∈ D then f v else limUnder (𝓝[D] v) f

def radialTip (W : Angle) (t : ℝ≥0) := radialInv W t (cis (W t))

def diskGenerated (W : Angle) (t : ℝ≥0) :=
  let f := radialInv W t
  let g := radialMap W t
  let U := radialDomain W t
  ContinuousOn f (closure D) ∧ DifferentiableOn ℂ f D ∧ BijOn f D U ∧ InvOn g f D U ∧
  deriv g 0 = (Real.exp t : ℂ) ∧
  U = connectedComponentIn (D \ radialTip W '' Icc 0 t) 0

def noCollisionTime (X : Angle) (t : ℝ≥0) :=
  (∀ᵐ u ∂volume.restrict (Icc 0 (t : ℝ)), X u.toNNReal ∈ Ioo 0 (2*π)) ∧
  IntervalIntegrable (fun u : ℝ => (X u.toNNReal)⁻¹) volume 0 t ∧
  IntervalIntegrable (fun u : ℝ => (2*π - X u.toNNReal)⁻¹) volume 0 t

def cotInt (X : Angle) (t : ℝ≥0) := ∫ u in (0 : ℝ)..t, Real.cot (X u.toNNReal/2)

structure Radial where
  W : Angle
  V : ℕ → Angle
  life : ℝ≥0∞
deriving Inhabited

namespace Radial

instance : MeasurableSpace Radial := observed fun r : Radial =>
  (r.W,r.V,r.life,decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))

def tip (r : Radial) := radialTip r.W
def trace (r : Radial) (t : ℝ≥0) := r.tip '' Icc 0 t
def dom (r : Radial) := radialDomain r.W
def g (r : Radial) := radialMap r.W
def inv (r : Radial) := radialInv r.W

def valid (r : Radial) :=
  ContinuousOn r.tip {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < r.life → diskGenerated r.W t

def rest (r : Radial) (s : ℝ≥0) : Radial :=
  ⟨fun t => r.W (s+t),fun i t => r.V i (s+t),r.life - s⟩

def atCut (r : Radial) (a : CircleWord) (t : ℝ≥0) : CircleWord :=
  ⟨r.W t, List.ofFn fun i : a.Idx => (r.V i.val t,a.ρ i,a.turns i)⟩

def gap (r : Radial) (a : CircleWord) (i : a.Idx) : Angle :=
  fun t => r.V i.val t + a.offset i - r.W t

def frozen (r : Radial) (a : CircleWord) :=
  Continuous r.W ∧ (∀ i, Continuous (r.V i)) ∧
  (∀ i, a.data.length ≤ i → r.V i = fun _ => 0) ∧
  ∀ t : ℝ≥0, r.life ≤ (t : ℝ≥0∞) →
    r.W t = r.W r.life.toNNReal ∧ ∀ i, r.V i t = r.V i r.life.toNNReal

/-- Angular velocity qμ. With X = V-W this convention uses minus
the Brownian motion of the gap equation. -/
def solves (r : Radial) (q μ : ℝ) (a : CircleWord) (B : Angle) :=
  r.frozen a ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ r.life →
    (r.atCut a t).ordered ∧ ((r.atCut a t).killed ↔ (t : ℝ≥0∞) = r.life) ∧
    (∀ i, noCollisionTime (r.gap a i) t ∧
      r.V i.val t = a.v i + cotInt (r.gap a i) t) ∧
    r.W t = a.w + Real.sqrt q * B t + q*μ*t -
      (∑ i : a.Idx, a.ρ i * cotInt (r.gap a i) t)/2)

def past (r : Radial) (t : ℝ≥0) :=
  (fun s => r.W (min t s), fun i s => r.V i (min t s),
   if r.life ≤ (t : ℝ≥0∞) then r.life else ⊤)

def oneGap (r : Radial) (t : ℝ≥0) := r.V 0 t - r.W t

def path (r : Radial) : Curve :=
  Curve.ofFun fun u => if u < 1 then pt (r.tip (u/(1-u)).toNNReal) else pt 0

end Radial

def RadialSDE {Ω : Type} [mΩ : MeasurableSpace Ω] (q μ : ℝ) (a : CircleWord)
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Radial) (B : ℝ≥0 → Ω → ℝ) :=
  IsProbabilityMeasure P ∧ Measurable X ∧ InteractingSLE.IsFilteredBrownianReal F B P ∧
  Adapted F (fun t ω => (X ω).past t) ∧
  ∀ᵐ ω ∂P, (X ω).solves q μ a (fun t => B t ω)

def RadialLaw (q μ : ℝ) (a : CircleWord) (ν : Measure Radial) :=
  ∃ (e : Experiment) (F : Filtration ℝ≥0 e.sigma) (X : e.space → Radial) (B : ℝ≥0 → e.space → ℝ),
    RadialSDE q μ a e.law F X B ∧ HasLawOn e.law X ν

def radial (q μ : ℝ) (a : CircleWord) := Classical.epsilon (RadialLaw q μ a)

end IGBlueprint
