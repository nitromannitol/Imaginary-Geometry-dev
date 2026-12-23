import IGBlueprint.S80ClockData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def selectedTransitions (p : PairParameters) (M : OuterObservation)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut) :=
  StrictMono s ∧ Tendsto s atTop atTop ∧
    (∀ n, IsProbabilityMeasure (μ n) ∧
      ∀ᵐ I ∂μ n, I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n ∧
        0 < I.successProbability p ∧
        ∀ i < n, ∀ᵐ J ∂I.growthLaw p (s i), J.marked ∧ J.separated) ∧
    ∀ i n, i < n →
      μ i = Measure.bind (μ n) (fun I =>
        (I.growthLaw p (s i)).withDensity
          (fun J => J.successProbability p / I.successProbability p))

def removeSelection (p : PairParameters) (μ : Measure AnnularCut) :=
  μ.withDensity fun I => (I.successProbability p)⁻¹

abbrev markedHistory (M : OuterObservation) := (ℕ → AnnularCut) × Fld (win (pt ⁻¹' (M.region \ {pt 0})))

def gaussianSteps (p : PairParameters) (s : ℕ → ℝ)
    (ζ : Measure ℝ) (R : Measure (ℕ → AnnularCut)) :=
  let C := fun (I : ℕ → AnnularCut) n => (I n).slope p
  let c := fun I => limUnder atTop (C I)
  (∀ᵐ I ∂ R, Tendsto (C I) atTop (𝓝 (c I))) ∧ R.map c = ζ ∧
    ∀ n (f : ℝ × (Fin (n+1) → ℝ) → ℝ≥0∞), Measurable f →
      (∫⁻ I, f (c I,fun i => C I i) ∂ R) =
        ∫⁻ b, ∫⁻ X, f (b,fun i => b+X ((s i)⁻¹.toNNReal))
          ∂Classical.epsilon (fun P : Measure (ℝ≥0 → ℝ) =>
            ∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
              IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω u => B u ω) P) ∂ζ

def unselectedEntrance (p : PairParameters) (M : OuterObservation)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut) (R : Measure (markedHistory M)) :=
  let I := fun (x : markedHistory M) n => x.1 n
  let h := fun (x : markedHistory M) => x.2
  let ν := fun n => removeSelection p (μ n)
  (∀ n, R.map (fun x => I x n) = ν n ∧
    (∀ C : ℝ, (ν n) {J | |J.slope p| ≤ C} < ⊤) ∧
    Conditional R (fun x => I x n) id
      (fun J Q => HasLawOn Q (fun x => restrictField J.window (h x)) (J.gaussian p))) ∧
  (∀ i n, i < n → Given R (fun x => I x n) (fun x => I x i) (fun J => J.growthLaw p (s i))) ∧
  (∀ᵐ x ∂ R, (∀ n, (I x n).modulus = s n) ∧
    (⋃ n, (I x n).region) = M.region \ {pt 0} ∧
    ∀ i n, i < n → (I x n).stub.StrictPrefix (I x i).stub) ∧
  (∀ n, (R.withDensity (fun x => (I x n).successProbability p)).map (fun x => I x n) = μ n)

def annularLimit (p : PairParameters) (x : ℕ → AnnularCut) :=
  limUnder atTop (fun n => (x n).slope p)

def OuterObservation.regularDisk (p : PairParameters) (M : OuterObservation) (c : ℝ) :=
  gffLaw dWin (fun z => M.diskMean p z+c*Real.log (‖z‖⁻¹))

def OuterObservation.diskFieldAtZero (_p : PairParameters) (M : OuterObservation)
    (h : Fld (win (pt ⁻¹' (M.region \ {pt 0})))) :=
  pullAdd (win (D \ {0})) (localCoord M.diskChart) (fun _ => 0) h

def AnnularCut.geometricRay (I : AnnularCut) :=
  Classical.epsilon fun e : PlaneRay => e.geometricTo I.time ∧ I.stub = e.prefixTo I.time

def durableInitial (p : PairParameters) (M : OuterObservation)
    (c t : ℝ) (P : Measure (markedHistory M)) :=
  let G := fun (x : markedHistory M) => ((x.1 0).geometricRay).prefixTo t
  (∀ᵐ x ∂P, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c) ∧
    ∃ e : PlaneRay, e.geometricTo t ∧ e.prefixTo t = G x ∧
      ∀ n, (x.1 n).time ≤ t → (x.1 n).stub = e.prefixTo (x.1 n).time) ∧
  P.map G ≪ (wpLaw p.q p.ρ (-c/Real.sqrt p.q)).map (fun e => e.prefixTo t)

end IGBlueprint
