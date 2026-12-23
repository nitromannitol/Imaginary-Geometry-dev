import IGBlueprint.S80EntranceData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def Curve.windingEnds (p : PairParameters) (A : Curve) (j₀ j₁ : ℝ) :=
  ∃ θ : ℝ → ℝ, A.argLift θ ∧
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r)
      (𝓝[>] 0) (𝓝 j₀) ∧
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.lastRadius r)/Real.log r)
      atTop (𝓝 j₁)

def windingStats (p : PairParameters) (A : Curve) :=
  Classical.epsilon fun j : ℝ × ℝ => A.windingEnds p j.1 j.2

def canonicalStub (p : PairParameters) (β t : ℝ) :=
  (wpLaw p.q p.ρ (-β/Real.sqrt p.q)).map (fun a => a.prefixTo t)

def integerReference : Measure ℤ :=
  normalize (weight Measure.count (fun j => (1/2 : ℝ)^(j.natAbs+1)))

def stubReference (p : PairParameters) (j : ℝ × ℝ) (s t : ℝ) :=
  (canonicalStub p j.1 s).prod ((canonicalStub p.swap j.2 t).prod integerReference)

def tailStubObservation (n : ℕ) (A : Curve) := retainedPair A (-(n : ℝ)) (-(n : ℝ))

def fixedEnds (p : PairParameters) (j : ℝ × ℝ) (P : Measure DirectedPair) :=
  OrderedResampling p P ∧ ∀ᵐ x ∂P, x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2

def circlePhase (p : PairParameters) (e : PlaneRay) (t : ℝ) :=
  -e.reciprocalCenter p.ρ t

def angleCorrection (p : PairParameters) (e : PlaneRay) (t : ℝ) :=
  p.ρ*e.reciprocalGap t/(p.ρ+2)+e.reciprocalCorrection t

def circleVariance (p : PairParameters) := 4*p.q/(p.ρ+2)^2
def circleDrift (p : PairParameters) (β : ℝ) := -β/AnnularCut.γ p

def driftAcross (m₀ m₁ s t : ℝ) :=
  m₀*(min t 0-min s 0)+m₁*(max t 0-max s 0)

def CircleBrownian (v m₀ m₁ : ℝ) (P : Measure (ℝ → ℝ)) :=
  IsProbabilityMeasure P ∧
    (∃ (N : Experiment) (X : N.space → ℝ → ℝ), (∀ᵐ ω ∂N.law, Continuous (X ω)) ∧ HasLawOn N.law X P) ∧
    (∀ t, HasLawOn P (fun X => cis (X t)) uniformPhase) ∧
    ∀ (n : ℕ) (t : ℕ → ℝ), StrictMono t →
      let Δ := fun i : Fin n => fun X => X (t (i.val+1))-X (t i.val)
      iIndepFun Δ P ∧ IndepFun (fun X => cis (X (t 0))) (fun X i => Δ i X) P ∧
        ∀ i, NormalAt (P.map (Δ i)) (driftAcross m₀ m₁ (t i.val) (t (i.val+1)))
          (v*(t (i.val+1)-t i.val))

def circleTails (n : ℕ) (X : ℝ → ℝ) :=
  (fun t => cis (X (min t (-(n : ℝ)))),
   fun t => cis (-(X (max (-t) n))),
   X n-X (-(n : ℝ)))

def midDisplacement (S : ℝ) (X : ℝ → ℝ) := X S-X (-S)

def recentCircle (S : ℝ) (X : ℝ → ℝ) :=
  (fun t => cis (X (max (-S) (min t S))),midDisplacement S X)

def commonTailValue {Ω : Type} [MeasurableSpace Ω] {X : Type} [MeasurableSpace X]
    (P : Measure Ω) (F : ℕ → Ω → X) (V : Ω → ℝ) :=
  ∃ N, ∀ n ≥ N, Recovers P (F n) V

def stubWithInteger (p : PairParameters) (n : ℕ) (x : (PlaneRay × PlaneRay) × ℤ) :=
  let t := -(n : ℝ)
  let a := x.1.1
  let b := x.1.2
  let Δ := fullTurn*x.2-circlePhase p a t-circlePhase p b t
  let L := Δ-angleCorrection p a t-angleCorrection p b t
  (a.prefixTo t,b.prefixTo t,
    (⌊(L+(a.η t).arg+(b.η t).arg)/fullTurn⌋ : ℤ))

def twoCanonicalEnds (p : PairParameters) (j : ℝ × ℝ) :=
  ((wpLaw p.q p.ρ (-j.1/Real.sqrt p.q)).prod
    (wpLaw p.q p.ρ (-j.2/Real.sqrt p.q))).prod integerReference

end IGBlueprint
