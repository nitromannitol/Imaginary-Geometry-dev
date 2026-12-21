import IGBlueprint.Radial

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- A finite stopping time for the completed natural filtration. H is
the type of the entire retained history at a deterministic time. -/
def RecordStop {Ω H ι : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace ι] [LE ι] (P : Measure Ω) (past : Ω → ι → H) (τ : Ω → ι) :=
  AEMeasurable τ P ∧ ∀ t, Known P (observed (fun ω => past ω t)) {ω | τ ω ≤ t}

def OneRadial (q ρ μ w x : ℝ) := radial q μ (.one w (w+x) ρ)

def Radial.resume (r : Radial) (s : ℝ≥0) :=
  ∀ t : ℝ≥0, (↑(s+t) : ℝ≥0∞) < r.life →
    r.tip (s+t) = r.inv s ((r.rest s).tip t) ∧
    EqOn (r.inv (s+t)) (r.inv s ∘ (r.rest s).inv t) (closure D)

def Radial.record (r : Radial) (a : CircleWord) (t : ℝ≥0) :=
  (t,r.past t,r.atCut a t)

def RadialStrong (q μ : ℝ) (a : CircleWord) : Prop :=
  ∀ (e : Experiment) (F : Filtration ℝ≥0 e.sigma)
    (X : e.space → Radial) (B : ℝ≥0 → e.space → ℝ),
    RadialSDE q μ a e.law F X B →
    ∀ t, Recovers e.law (fun ω s => B (min t s) ω) (fun ω => (X ω).past t)

def RadialMarkov (q μ : ℝ) (a : CircleWord) :=
  let P := radial q μ a
  ∀ τ : Radial → ℝ≥0, RecordStop P Radial.past τ →
    let ν := P.restrict {r | (τ r : ℝ≥0∞) < r.life}
    (∀ᵐ r ∂ν, r.resume (τ r)) ∧
    Given ν (fun r => r.record a (τ r)) (fun r => r.rest (τ r))
      (fun z => radial q μ z.2.2)

/-- Law-free equation driven by a fixed Brownian sample in the
force-minus-driver sign. Includes both non-sticky endpoint conditions. -/
def GapEq (q ρ μ : ℝ) (B X : Angle) :=
  Continuous X ∧ X 0 ∈ Icc 0 (2*π) ∧
  ∀ t, X t ∈ Icc 0 (2*π) ∧ noCollisionTime X t ∧
    X t = X 0 + Real.sqrt q * B t - q*μ*t + (ρ+2)/2 * cotInt X t

def gapDensity (q ρ μ x : ℝ) :=
  Real.exp (-2*μ*x) * Real.sin (x/2) ^ (2*(ρ+2)/q)

def gapLaw (q ρ μ : ℝ) :=
  normalize (weight (volume.restrict (Ioo 0 (2*π))) (gapDensity q ρ μ))

def delay (X : Angle) (b : ℝ) := sInf {t : ℝ≥0∞ | ∃ u, X u = b ∧ (u : ℝ≥0∞) = t}

def LevelBounds (q ρ μ : ℝ) :=
  (∀ b ∈ Ioo (0 : ℝ) (2*π), ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ x ∈ Icc (0 : ℝ) (2*π), ∀ w : ℝ, ∀ t : ℝ≥0,
      (OneRadial q ρ μ w x).real {r | (t : ℝ≥0∞) ≤ delay r.oneGap b} ≤ C*Real.exp (-c*t)) ∧
  (ρ < avoid q → ∃ M : ℝ≥0∞, M < ⊤ ∧
    ∀ x ∈ Icc (0 : ℝ) (2*π), ∀ w : ℝ, ∀ b ∈ Icc (0 : ℝ) (2*π),
      (∫⁻ r, delay r.oneGap b ∂OneRadial q ρ μ w x) ≤ M)

def GapContraction (q ρ μ : ℝ) :=
  ∀ B X Y, GapEq q ρ μ B X → GapEq q ρ μ B Y →
    ∀ s t : ℝ≥0, s ≤ t →
      |X t - Y t| ≤ Real.exp (-((ρ+2)/4) * ((t : ℝ)-s)) * |X s - Y s|

def Nonmerger (μ : ℝ) :=
  ∀ x ∈ Ioo (0 : ℝ) (2*π), ∀ y ∈ Ioo (0 : ℝ) (2*π), x ≠ y →
  ∀ (e : Experiment) (B : ℝ≥0 → e.space → ℝ), IsProbabilityMeasure e.law →
    IsBrownianReal B e.law →
    ∀ᵐ ω ∂e.law, ∀ X Y, GapEq 2 0 μ (fun t => B t ω) X →
      GapEq 2 0 μ (fun t => B t ω) Y → X 0 = x → Y 0 = y → ∀ t, X t ≠ Y t

end IGBlueprint
