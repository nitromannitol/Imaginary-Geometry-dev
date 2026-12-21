import IGBlueprint.QuotientField

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Signed parameters. The field in a joint measure has its fixed
singularities removed. For a counterflow in a positive-χ chart,
negate the resulting field as well. -/

structure Seed where
  q : ℝ
  ρ : ℝ
  b : ℝ
deriving Inhabited

namespace Seed

def good (p : Seed) := 0 < p.q ∧ -2 < p.ρ
def σ (p : Seed) := chi p.q
def r (p : Seed) := (p.ρ+2)*lam p.q
def A (p : Seed) := p.r / fullTurn - p.σ
def a (p : Seed) := 2*p.σ + p.A
def C (p : Seed) := π*p.σ/2 - p.ρ*π/(2*Real.sqrt p.q)
def μ (p : Seed) := -p.b/Real.sqrt p.q
def singularity (p : Seed) := insertion (-p.A) (-p.b)
def total (p : Seed) {U : Window} (h : Fld U) := addSing (-p.A) (-p.b) 0 h
def rayLaw (p : Seed) := wpLaw p.q p.ρ p.μ

def flow (k α β : ℝ) : Seed := ⟨k,2-k+fullTurn*α/lam k,β⟩
def counter (K α β : ℝ) : Seed := ⟨K,2-K-fullTurn*α/lam K,-β⟩

end Seed

def punctured := win (D \ {0})
abbrev PlanePair (p : Seed) := PlaneRay × WPField p.r

namespace PlaneRay

def exterior (e : PlaneRay) (s : ℝ) := pt ⁻¹' e.domain s
def outside (e : PlaneRay) (s : ℝ) := (e.trace s)ᶜ
def lifted (e : PlaneRay) (ρ s : ℝ) :=
  CircleWord.reciprocal (-e.U s) (-e.V s) ρ

def normalized (e : PlaneRay) := e.U 0 = fracTurn (e.U 0)
def forget (e : PlaneRay) : PlaneRay := ⟨e.U,fun _ => 0,e.η⟩

/-- Normalized logarithm on an exterior domain. -/
def extLog (e : PlaneRay) (s : ℝ) (f : ℂ → ℂ) :=
  Classical.epsilon fun g => DifferentiableOn ℂ g (e.exterior s) ∧
    Tendsto g (cocompact ℂ) (𝓝 0) ∧ ∀ z ∈ e.exterior s, Complex.exp (g z) = f z

def jCoord (e : PlaneRay) (s : ℝ) := localCoord (e.j s)

/-- The correction between the two *regular* fields. -/
def chartTerm (e : PlaneRay) (p : Seed) (s : ℝ) (z : ℂ) :=
  let Q := e.extLog s (fun x => x * e.jCoord s x / Real.exp s)
  let L := e.extLog s (fun x => -x^2 * deriv (e.jCoord s) x / Real.exp s)
  p.a*(Q z).im - p.σ*(L z).im + p.b*(Q z).re + p.b*s - π*p.σ

/-- Lift by the continuous exterior driver U, so that a positive
turn of U adds exactly r. -/
def extMean (e : PlaneRay) (p : Seed) (s : ℝ) (z : ℂ) :=
  (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s z) + e.chartTerm p s z

def loss (e : PlaneRay) (z : ℂ) := sSup {s | z ∈ e.exterior s}

def mean (e : PlaneRay) (p : Seed) (s : ℝ) (z : ℂ) :=
  if z ∈ e.exterior s then e.extMean p s z
  else limUnder (𝓝[<] (e.loss z)) (fun t => e.extMean p t z)

def hasBanks (e : PlaneRay) (p : Seed) (s : ℝ) :=
  Harmonic (e.outside s) (e.mean p s) ∧ ∀ z ∈ e.outside s \ e.exterior s,
    Tendsto (fun t => e.extMean p t z) (𝓝[<] (e.loss z)) (𝓝 (e.mean p s z))

/-- Infinity has no test in the physical plane. Compare the restart
by restriction to the punctured disk. -/
def rechart (e : PlaneRay) (p : Seed) (s : ℝ) (h : WPField p.r) :=
  let f := localCoord (e.inv s)
  h.inChart punctured f (fun z => -e.chartTerm p s (f z))

end PlaneRay

end IGBlueprint
