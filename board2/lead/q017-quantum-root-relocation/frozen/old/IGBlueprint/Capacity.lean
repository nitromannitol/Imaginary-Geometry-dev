import IGBlueprint.RayFamilies

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Grounded projections of compact smooth plateaux. The Dirichlet
Riesz vector of -Δg/(2π) on U minus K is the orthogonal projection
of g. Testing it by φ gives the indicated cross covariance. -/

def capacity (U : Window) (K : Set ℂ) :=
  sInf {c | ∃ g, plateau K U g 1 ∧ c = energy (points U) g}

def plateProj (U : Window) (K : Set ℂ) (g : ℂ → ℝ) : Fld U :=
  Classical.epsilon fun v => ∀ φ : Test U, v φ = greenCov (points U \ K) (negLap g) φ

def plateU (U : Window) (K : Set ℂ) (g : ℂ → ℝ) :=
  regular U g - plateProj U K g

def plateVar (U : Window) (K : Set ℂ) (g : ℂ → ℝ) :=
  greenCov (points U \ K) (negLap g) (negLap g)

def plateQ (U : Window) (K : Set ℂ) (g : ℂ → ℝ) := energy (points U) g - plateVar U K g

def plateB {U : Window} (m g : ℂ → ℝ) (M : Fld U) :=
  (M - regular U m) (asTest U (negLap g))

def discreteGaussian (P B c : ℝ) (i : ℤ) :=
  Real.exp (-P*B*i - P^2*c*(i : ℝ)^2/2)

def discreteLaw (P B c : ℝ) :=
  normalize (weight Measure.count (discreteGaussian P B c))

def BankLaw {U : Window} (r : ℝ) (m g : ℂ → ℝ) (K : Set ℂ)
    (ν : Measure (ℤ × Fld U)) :=
  let u := plateU U K g
  let c := capacity U K
  0 < c ∧ plateQ U K g = c ∧
  ∀ i : ℤ, ∃ M₀ : Fld U,
    (∀ᵐ y ∂ν, y.2 = M₀ + (r*((y.1-i : ℤ) : ℝ)) • u) ∧
    (∀ j : ℤ, 0 < ν {y | y.1 = j}) ∧
    HasLawOn ν (fun y => y.1-i) (discreteLaw r (plateB m g M₀) c)

/-- Including the compact exit itself by enlarging the observation
window. No absolute integer in the stopping decision. -/
def GeometricExit {U : Window} (V : Window) (J : Measure (ExitPair U)) (τ : PlaneRay → ℝ) :=
  RecordStop (J.map Prod.fst) PlaneRay.unmarked τ ∧
  ∀ᵐ x ∂J, τ x.1 ≤ x.1.exitTime V

def BankPosterior {U : Window} (J : Measure (ExitPair U)) (τ : PlaneRay → ℝ)
    (r : ℝ) (m g : ℂ → ℝ) :=
  let Z := fun x : ExitPair U => x.1.prefixTo (τ x.1)
  let N := fun x : ExitPair U => x.1.index (τ x.1)
  ∃ M : ExitPair U → Fld U,
    GreenGiven J (readSigma J (fun x => (Z x,N x))) Prod.snd M
      (fun x => points U \ (Z x).finiteTrace) ∧
    Conditional J Z (fun x => (N x,M x)) (fun z => BankLaw r m g z.finiteTrace)

def divergent (U : Window) (Z : OpenPath) :=
  Tendsto (fun n => capacity U (Z n).finiteTrace) atTop atTop

def Ray.indices (U : Window) (γ : Ray) := fun i => (γ i).index (endTime U γ i)

def thickBoundary (U : Window) :=
  ∀ A, IsComp (onSphere U)ᶜ A → A.Nontrivial

def denseList {ι : Type} (U : Window) (z : ι → ℂ) :=
  range z ⊆ points U ∧ points U ⊆ closure (range z)

def geometries {ι : Type} (U : Window) (z : ι → ℂ) (γ : ι → Ray) :=
  fun i => Ray.geometry U (z i) (γ i)

def SameField {ι Ω : Type} [MeasurableSpace Ω] (b : Background) (k : ℝ)
    (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld b.U) (γ : Ω → ι → Ray) :=
  flowing k ∧ b.fits (.flow k 0 0) ∧ IsProbabilityMeasure P ∧ HasLawOn P h b.law ∧
  ∀ i, RaySample b (.flow k 0 0) P (z i) (θ i) h (fun x => γ x i)

end IGBlueprint
