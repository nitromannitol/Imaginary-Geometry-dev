import IGBlueprint.RadialMarkov

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Marked growth in the plane, centered at zero. Real log capacity
runs from minus infinity. A continuous real lift of the driver is
a coordinate for the path space. In a modulo experiment its value at
the observation time is taken only modulo one turn. -/

def fullTurn := 2 * π

def unboundedComp (K : Set ℂ) : Region :=
  connectedComponentIn (pt '' K)ᶜ pole

def reciprocalDisk (K : Set ℂ) (t : ℝ) (f : SphereMap) :=
  Extended f disc (unboundedComp K) ∧ f (pt 0) = pole ∧
    deriv (localCoord (invert ∘ f)) 0 = (Real.exp (-t) : ℂ)

def exteriorInverse (K : Set ℂ) (t : ℝ) :=
  Classical.epsilon fun f => reciprocalDisk K t f ∧ ∀ z ∉ closure disc, f z = pole

def fracTurn (w : ℝ) := (cis w).arg

structure PlaneRay where
  U : ℝ → ℝ
  X : ℝ → ℝ
  η : ℝ → ℂ
deriving Inhabited

namespace PlaneRay

instance : MeasurableSpace PlaneRay := observed fun a : PlaneRay =>
  (a.U,a.X,a.η,decide (Continuous a.U ∧ Continuous a.η),decide (Continuous a.X))

def V (a : PlaneRay) (t : ℝ) := a.U t + a.X t
def trace (a : PlaneRay) (t : ℝ) := insert 0 (a.η '' Iic t)
def domain (a : PlaneRay) (t : ℝ) := unboundedComp (a.trace t)
def inv (a : PlaneRay) (t : ℝ) := exteriorInverse (a.trace t) t
def j (a : PlaneRay) (t : ℝ) := InverseOn (a.inv t) disc

def past (a : PlaneRay) (t : ℝ) :=
  fun s => let u := min s t
           (cis (a.U u),a.X u,a.η u)

def unmarked (a : PlaneRay) (t : ℝ) :=
  fun s => let u := min s t
           (cis (a.U u),a.η u)

def absolute (a : PlaneRay) (t : ℝ) : PlaneRay :=
  ⟨a.U ∘ min t,a.X ∘ min t,a.η ∘ min t⟩

def w (a : PlaneRay) (t : ℝ) := -fracTurn (a.U t)
def v (a : PlaneRay) (t : ℝ) := a.w t - a.X t

def initial (a : PlaneRay) (ρ t : ℝ) := CircleWord.reciprocal (a.w t) (a.v t) ρ

/-- Continue into the reciprocal chart with both exterior angles
negated and a common shift to normalize the starting driver. -/
def inward (a : PlaneRay) (s : ℝ) : Radial :=
  let u := fun t : ℝ≥0 => a.w s - (a.U (s+t) - a.U s)
  ⟨u,fun i t => if i = 0 then u t - a.X (s+t) else 0,⊤⟩

def atTip (a : PlaneRay) (s : ℝ) :=
  reciprocalDisk (a.trace s) s (a.inv s) ∧
    a.inv s (cpt (a.w s)) = pt (a.η s)

def step (a : PlaneRay) (s : ℝ) (t : ℝ≥0) :=
  let r := a.inward s
  diskGenerated r.W t ∧ a.inv s (pt (r.tip t)) = pt (a.η (s+t)) ∧
  ∀ z ∈ closure D, a.inv (s+t) (pt z) = a.inv s (pt (r.inv t z))

/-- No equation is imposed here on the separator X. -/
def geometricTo (a : PlaneRay) (T : ℝ) :=
  Tendsto a.η atBot (𝓝 0) ∧ ContinuousOn a.U (Iic T) ∧ ContinuousOn a.η (Iic T) ∧
  ∀ s ≤ T, a.X s ∈ Icc 0 fullTurn ∧ a.atTip s ∧
    ContinuousOn (a.inward s).tip {t : ℝ≥0 | s+t ≤ T} ∧
    ∀ t : ℝ≥0, s+t ≤ T → a.step s t

def generated (a : PlaneRay) := ∀ T, a.geometricTo T

def path (a : PlaneRay) :=
  Curve.ofFun fun t => if t ≤ 0 then pt 0 else if t < 1 then
    pt (a.η (Real.log (t/(1-t)))) else pole

def prefixTo (a : PlaneRay) (s : ℝ) :=
  Curve.ofFun fun t => if t ≤ 0 then pt 0 else pt (a.η (s + Real.log t))

def portion (a : PlaneRay) (s t : ℝ) :=
  Curve.ofFun fun u => pt (a.η (s+(t-s)*u))

def phase (a : PlaneRay) (ρ t : ℝ) := cis (a.U t + ρ * a.X t/(ρ+2))

def viewedAt (a : PlaneRay) (t : ℝ) : PlaneRay :=
  ⟨fun s => fracTurn (a.U t) + (a.U (s+t) - a.U t),
   fun s => a.X (s+t), fun s => (Real.exp (-t) : ℂ)*a.η (s+t)⟩

def record (a : PlaneRay) (ρ t : ℝ) := (t,a.past t,a.initial ρ t)

end PlaneRay

def uniformPhase := (normalize (volume.restrict (Ico (0 : ℝ) fullTurn))).map cis

def PlaneRestart (q ρ μ : ℝ) (P : Measure PlaneRay) (τ : PlaneRay → ℝ) :=
  Given P (fun a => a.record ρ (τ a)) (fun a => a.inward (τ a)) (fun z => radial q (-μ) z.2.2)

/-- The stationary entrance law. Initial phases are uniform independently
of the current gap. The innovation after any deterministic cut is the
radial Brownian innovation with sign of angular drift reversed. -/
def PlaneLaw (q ρ μ : ℝ) (P : Measure PlaneRay) :=
  IsProbabilityMeasure P ∧ (∀ᵐ a ∂P, a.generated ∧ Continuous a.X ∧ a.U 0 = fracTurn (a.U 0)) ∧
  ∀ t : ℝ, P.map (fun a => a.viewedAt t) = P ∧
    HasLawOn P (fun a => (a.phase ρ t,a.X t)) (uniformPhase.prod (gapLaw q ρ μ)) ∧
    PlaneRestart q ρ μ P (fun _ => t)

def wpLaw (q ρ μ : ℝ) := Classical.epsilon (PlaneLaw q ρ μ)
def wpTrace (q ρ μ : ℝ) := (wpLaw q ρ μ).map PlaneRay.path

end IGBlueprint
