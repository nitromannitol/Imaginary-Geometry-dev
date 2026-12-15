import IGBlueprint.S80Clock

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

abbrev markedHistory (M : OuterObservation) := (ℕ → AnnularCut) × Fld (win (pt ⁻¹' M.region))

def gaussianSteps (p : PairParameters) (s : ℕ → ℝ)
    (ζ : Measure ℝ) (R : Measure (ℕ → AnnularCut)) :=
  let C := fun (I : ℕ → AnnularCut) n => (I n).slope p
  let c := fun I => limUnder atTop (C I)
  (∀ᵐ I ∂R, Tendsto (C I) atTop (𝓝 (c I))) ∧ R.map c = ζ ∧
    ∀ n (f : ℝ × (Fin (n+1) → ℝ) → ℝ≥0∞), Measurable f →
      (∫⁻ I, f (c I,fun i => C I i) ∂R) =
        ∫⁻ b, ∫⁻ X, f (b,fun i => b+X ((s i)⁻¹.toNNReal))
          ∂Classical.epsilon (fun P : Measure (ℝ≥0 → ℝ) =>
            IsBrownianReal (fun u B => B u) P) ∂ζ

def unselectedEntrance (p : PairParameters) (M : OuterObservation)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut) (R : Measure (markedHistory M)) :=
  let I := fun (x : markedHistory M) n => x.1 n
  let h := fun (x : markedHistory M) => x.2
  let ν := fun n => removeSelection p (μ n)
  (∀ n, R.map (fun x => I x n) = ν n ∧
    (∀ C : ℝ, (ν n) {J | |J.slope p| ≤ C} < ⊤) ∧
    Conditional R (fun x => I x n) id
      (fun J Q => HasLawOn Q (fun x => restrictField J.window (h x)) (J.gaussian p))) ∧
  (∀ i n, i < n → ν i = Measure.bind (ν n) (fun J => J.growthLaw p (s i))) ∧
  (∀ᵐ x ∂R, (∀ n, (I x n).modulus = s n) ∧
    (⋃ n, (I x n).region) = M.region \ {pt 0} ∧
    ∀ i n, i < n → (I x n).stub.StrictPrefix (I x i).stub) ∧
  (∀ n, (R.withDensity (fun x => (I x n).successProbability p)).map (fun x => I x n) = μ n)

theorem n80_4 (p : PairParameters) (M : OuterObservation) (hp : p.good) (hM : M.good)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut)
    (h : selectedTransitions p M s μ) :
    ∃ R : Measure (markedHistory M), unselectedEntrance p M s μ R ∧
      ∃! ζ : Measure ℝ, (∀ c : ℝ, ζ (Icc (-c) c) < ⊤) ∧
        gaussianSteps p s ζ (R.map Prod.fst) := by
  sorry

def annularLimit (p : PairParameters) (x : ℕ → AnnularCut) :=
  limUnder atTop (fun n => (x n).slope p)

def OuterObservation.regularDisk (p : PairParameters) (M : OuterObservation) (c : ℝ) :=
  gffLaw dWin (fun z => M.diskMean p z+c*Real.log (‖z‖⁻¹))

def OuterObservation.diskFieldAtZero (p : PairParameters) (M : OuterObservation)
    (h : Fld (win (pt ⁻¹' M.region))) :=
  let F := localCoord M.diskChart
  pullAdd dWin F (fun z => -chi p.q*(deriv F z).arg + AnnularCut.γ p*(z.arg-(F z).arg)) h

def AnnularCut.geometricRay (I : AnnularCut) :=
  Classical.epsilon fun e : PlaneRay => e.geometricTo I.time ∧ I.stub = e.prefixTo I.time

def durableInitial (p : PairParameters) (M : OuterObservation)
    (c t : ℝ) (P : Measure (markedHistory M)) :=
  let G := fun (x : markedHistory M) => ((x.1 0).geometricRay).prefixTo t
  (∀ᵐ x ∂P, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c) ∧
    ∃ e : PlaneRay, e.geometricTo t ∧ e.prefixTo t = G x ∧
      ∀ n, (x.1 n).time ≤ t → (x.1 n).stub = e.prefixTo (x.1 n).time) ∧
  P.map G ≪ (wpLaw p.q p.ρ (-c/Real.sqrt p.q)).map (fun e => e.prefixTo t)

/-- The reference on an initial segment includes its whole past
from minus infinity in physical log-capacity time. -/
theorem n80_5 (p : PairParameters) (M : OuterObservation) (hp : p.good) (hM : M.good)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut) (R : Measure (markedHistory M))
    (h : unselectedEntrance p M s μ R)
    (ζ : Measure ℝ) (hζ : gaussianSteps p s ζ (R.map Prod.fst)) :
    let F := fun x : markedHistory M => annularLimit p x.1
    ∃ L : ℝ → Measure (markedHistory M), R = Measure.bind ζ L ∧
      ∀ᵐ c ∂ζ,
        IsProbabilityMeasure (L c) ∧
        HasLawOn (L c) (M.diskFieldAtZero p ∘ Prod.snd) (M.regularDisk p c) ∧
        (∀ n, Conditional (L c) (fun x => x.1 n) id
          (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
        ∃ t₀ : ℝ, ∀ t ≤ t₀,
          durableInitial p M c t (L c) ∧
          durableInitial p M c t (normalize ((L c).withDensity
            (fun x => (x.1 0).successProbability p))) ∧
          (∀ᵐ x ∂L c, F x = c) := by
  sorry

end IGBlueprint
