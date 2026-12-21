import IGBlueprint.S39Ends

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! An observation in a perforated window uses its absolute
field. When the seed or a requested piece leaves the testing
window, report failure. The pocket is a property of the seed
and stopped traces, even in the presence of an obstacle. -/

abbrev Fork := Fin 2 → Curve
abbrev TrialRecord := ℂ × Option Fork

def Fork.union (a : Fork) := (a 0).finiteTrace ∪ (a 1).finiteTrace
def Fork.pocket (a : Fork) := connectedComponentIn a.unionᶜ 0

def Fork.encloses (a : Fork) :=
  closure D ⊆ a.pocket ∧ Bornology.IsBounded a.pocket ∧ JordanDisk (pt '' a.pocket)

structure AnnularTrial where
  V : RingDomain
  A : RingDomain
  O : RingDomain
  center : ℂ
  radius : ℝ
  tilt : ℝ
  duration : Fin 2 → ℝ
  observe : ℂ × Patch → Option Fork
  geometric : Set TrialRecord
  good : Set TrialRecord

namespace AnnularTrial

variable (d : AnnularTrial)

def seeds := Metric.ball d.center d.radius

def angle (θ : ℝ) (i : Fin 2) := θ + π + (if i = 0 then -d.tilt else d.tilt)

def joint (z : ℂ) (U : Window) (γ : Fin 2 → Ray) : Fork :=
  fun i => Ray.front U z (γ i) (d.duration i)

def stays (z : ℂ) (U W : Window) (γ : Fin 2 → Ray) :=
  (∀ i, Ray.live (around U z) (γ i) (d.duration i)) ∧ (d.joint z U γ).union ⊆ points W

/-- The actual graph on every buffer. The comparison is tested
also in the common experiment with any prescribed incoming ray. -/
def actual (θ : ℝ) :=
  ∀ (U W : Window), W ≤ U → W ≤ d.V.base →
  ∀ z ∈ d.seeds ∩ points U,
  ∀ (m : ℂ → ℝ), properMean U m →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld U)
    (γ : Ω → Fin 2 → Ray),
    SameField (.proper U m) 2 P (fun _ => z) (d.angle θ) h γ →
    (∀ᵐ x ∂P, d.observe (z,⟨W,restrictField W (h x)⟩) =
      if d.stays z U W (γ x) then some (d.joint z U (γ x)) else none) ∧
    ∀ (w : ℂ) (a : Ω → Ray), ordinarySample P (.proper U m) 2 w θ h a →
      ∀ᵐ x ∂P, let Y := d.joint z U (γ x)
        d.stays z U W (γ x) → (z,some Y) ∈ d.geometric → w ∉ closure Y.pocket →
          Disjoint (Ray.rangeAt U w (a x)) Y.pocket

def setup (θ : ℝ) :=
  d.V.fits d.A ∧ d.A.fits d.O ∧ 1 < d.O.lo ∧
  0 < d.radius ∧ closure d.seeds ⊆ points d.V.base ∧ d.tilt ∈ Ioo 0 (π/2) ∧
  Measurable d.observe ∧ (∀ (z : ℂ) (B : Patch), z ∉ points B.dom → d.observe (z,B) = none) ∧
  MeasurableSet d.geometric ∧ MeasurableSet d.good ∧ d.good ⊆ d.geometric ∧
  (∀ y ∈ d.geometric, y.1 ∈ d.seeds ∧ ∃ a, y.2 = some a ∧
    a.encloses ∧ a.union ⊆ points d.V.base) ∧ d.actual θ

/-- Only use readings on compactly buffered subwindows. The
shift may have nonzero trace along E, and need not be globally
absolutely continuous relative to the perforated field. -/
def buffered (W : Window) (n : ℕ) :=
  win {z ∈ points W | ‖z‖ < n+1 ∧ (n+1 : ℝ)⁻¹ < Metric.infDist z (points W)ᶜ}

def test {B : Window} (W : Window) (z : ℂ) (h : Fld B) :=
  let Y := fun n => d.observe (z,⟨buffered W n,restrictField (buffered W n) h⟩)
  if ∃ n, Y n ≠ none then Y (sInf {n | Y n ≠ none}) else none

def trial (E : Set ℂ) (f : ℂ → ℝ) :=
  let B := win (points d.A.base \ E)
  let W := win (points d.V.base \ E)
  let P := (normalize (volume.restrict d.seeds)).prod (gffLaw B f)
  P.map fun x => (x.1,d.test W x.1 x.2)

def closeTo (y : ℂ) (t : ℝ) :=
  {x ∈ d.good | ∃ a : Fork, x.2 = some a ∧ ∃ z ∈ a.union, ‖y-z‖ < t}

def onePoint :=
  let P := d.trial ∅ 0
  0 < P d.good ∧ ∃ C : ℝ, 0 < C ∧ ∀ y, ∀ t ∈ Ioo (0 : ℝ) 1,
    P (d.closeTo y t) ≤ ENNReal.ofReal (C*t^(3/4 : ℝ))

def stable :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℝ, 0 ≤ L → ∃ p : ℝ, 0 < p ∧
    ∀ E ⊆ closure (points d.A.base), IsCompact E → capacity d.O.base E < δ →
    ∀ f : ℂ → ℝ, LocallyIntegrableOn f (points d.A.base) →
      (∀ φ : Test d.A.base, (∫ z, f z * φ z)^2 ≤ L^2 * greenCov (points d.A.base) φ φ) →
      ENNReal.ofReal p ≤ d.trial E f d.geometric

end AnnularTrial

end IGBlueprint
