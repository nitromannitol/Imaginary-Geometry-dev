import IGBlueprint.S79GaussianData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def AnnularCut.radius (I : AnnularCut) :=
  ‖deriv (localCoord I.outer.diskChart) 0‖

def logCapacity (K : Set ℂ) (t : ℝ) :=
  ∃ f, reciprocalDisk K t f

def GreenKernel (A : Window) :=
  Classical.epsilon fun G : ℂ → ℂ → ℝ =>
    (∀ z ∈ points A, Harmonic (points A \ {z}) (G z) ∧
      Tendsto (fun w => G z w+Real.log ‖w-z‖) (𝓝[≠] z)
        (𝓝 (Real.log (Classical.epsilon (InteractingSLE.IsConformalRadius (points A) z)))) ∧
      ∀ w ∈ frontier (points A), Tendsto (G z) (𝓝[points A] w) (𝓝 0)) ∧
    ∀ z w, z ∈ points A → w ∈ points A → z ≠ w → G z w = G w z

def greenEnergy (U : Window) (ν : Measure ℂ) :=
  ∫⁻ z, ∫⁻ w, if z = w then ⊤ else ENNReal.ofReal (GreenKernel U z w) ∂ν ∂ν

def annClockLaw (M : OuterObservation) (C : ℝ → AnnularCut) (a b : ℝ) :=
  (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) ∧
  (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) ∧
  ∃ A > 0, ∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u →
    0 < (C t).modulus-(C u).modulus ∧ (C t).modulus-(C u).modulus ≤ A*(u-t)

def AnnularCut.regularFor (I : AnnularCut) (A B : Curve) :=
  I.separated ∧ markedPrefix I A ∧ I.stub.finish ∉ B.trace

def OuterObservation.diskMean (p : PairParameters) (M : OuterObservation) :=
  Classical.epsilon fun h : ℂ → ℝ =>
    Harmonic D h ∧ (∃ L, ∀ z ∈ D, |h z| ≤ L) ∧
      ∀ y ∉ M.boundary.changes, Tendsto h (𝓝[D] (cis y))
        (𝓝 (M.boundary.value y+AnnularCut.γ p*y))

def AnnularCut.diskField (p : PairParameters) (I : AnnularCut) (h : Fld I.window) :=
  let F := localCoord I.outer.diskChart
  let V := win (D ∩ (pt ∘ F) ⁻¹' I.region)
  pullAdd V F (fun z =>
    -chi p.q*(deriv F z).arg + AnnularCut.γ p*(z.arg-(F z).arg)) h

def fixedCircle (p : PairParameters) (I : AnnularCut) (a : ℝ) (h : Fld I.window) :=
  fieldCircle (I.diskField p h) 0 a - I.outer.diskMean p 0

def testCircle (I : AnnularCut) (a : ℝ) :=
  I.fill ⊆ I.outer.diskChart '' (pt '' Metric.ball (0 : ℂ) a)

end IGBlueprint
