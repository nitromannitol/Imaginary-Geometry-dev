import IGBlueprint.S80Entrance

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

theorem n81_1 (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) :
    (∀ᵐ x ∂P, let j := windingStats p x.1
      x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2 ∧
        windingStats p x.2 = j) ∧
    Recovers P Prod.fst (fun x => windingStats p x.1) ∧
    Recovers P Prod.snd (fun x => windingStats p x.1) ∧
    Conditional P (windingStats p ∘ Prod.fst) id (fun _ J => OrderedResampling p J) ∧
    (∀ β, ∀ᵐ x ∂canonicalPair p β, (windingStats p x.1).1 = β) ∧
    OrderedResampling p.swap (P.map directedReverse) := by
  sorry

def canonicalStub (p : PairParameters) (β t : ℝ) :=
  (wpLaw p.q p.ρ (-β/Real.sqrt p.q)).map (fun a => a.prefixTo t)

def integerReference : Measure ℤ :=
  normalize (weight Measure.count (fun j => (1/2 : ℝ)^(j.natAbs+1)))

def stubReference (p : PairParameters) (j : ℝ × ℝ) (s t : ℝ) :=
  (canonicalStub p j.1 s).prod ((canonicalStub p.swap j.2 t).prod integerReference)

def tailStubObservation (n : ℕ) (A : Curve) := retainedPair A (-(n : ℝ)) (-(n : ℝ))

def fixedEnds (p : PairParameters) (j : ℝ × ℝ) (P : Measure DirectedPair) :=
  OrderedResampling p P ∧ ∀ᵐ x ∂P, x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2

theorem n81_2 (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) (P : Measure DirectedPair)
    (hP : fixedEnds p j P) :
    ∃ N : ℕ, ∃ E : ℕ → Set DirectedPair,
      Monotone E ∧ (∀ n, MeasurableSet (E n)) ∧ P (⋃ n, E n)ᶜ = 0 ∧
      ∀ n ≥ N, ∀ m ≥ n,
        ((P.restrict (E n)).map (tailStubObservation m ∘ Prod.fst)) ≪
          stubReference p j (-(m : ℝ)) (-(m : ℝ)) := by
  sorry

def circlePhase (p : PairParameters) (e : PlaneRay) (t : ℝ) :=
  -e.reciprocalCenter p.ρ t

def angleCorrection (p : PairParameters) (e : PlaneRay) (t : ℝ) :=
  p.ρ*e.reciprocalGap t/(p.ρ+2)+e.reciprocalCorrection t

def circleVariance (p : PairParameters) := 4*p.q/(p.ρ+2)^2
def circleDrift (p : PairParameters) (β : ℝ) := -β/AnnularCut.γ p

def driftAcross (m₀ m₁ s t : ℝ) :=
  m₀*(min t 0-min s 0)+m₁*(max t 0-max s 0)

def CircleBrownian (v m₀ m₁ : ℝ) (P : Measure (ℝ → ℝ)) :=
  IsProbabilityMeasure P ∧ (∀ᵐ X ∂P, Continuous X) ∧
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

theorem n81_3 (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) :
    let R := twoCanonicalEnds p j
    (∀ β t, let P := wpLaw p.q p.ρ (-β/Real.sqrt p.q)
      Recovers P (fun e s => cis (circlePhase p e (min t s)))
        (fun e => (e.prefixTo t,angleCorrection p e t))) ∧
    (∃ P : Measure (ℝ → ℝ),
      CircleBrownian (circleVariance p) (circleDrift p j.1) (circleDrift p j.2) P ∧
      (∀ S > (0 : ℝ), ∃ (K : ℕ → ((ℝ → ℂ) × (ℝ → ℂ) × ℝ) → Measure ((ℝ → ℂ) × ℝ)),
        (∀ n, Given P (circleTails n) (recentCircle S) (K n)) ∧
        ∀ᵐ X ∂P, Tendsto
          (fun n => tv (K n (circleTails n X)) (P.map (recentCircle S))) atTop (𝓝 0)) ∧
      (∀ S > (0 : ℝ), ∀ n : ℕ, S < n →
        Conditional P (circleTails n) (midDisplacement S) (fun z J =>
          NormalAt J (S*z.2.2/n) (2*circleVariance p*S*(1-S/n)))) ∧
      ∃ F : ℕ → ((ℝ → ℂ) × (ℝ → ℂ) × ℝ) → Curve × Curve × ℤ,
        (∀ n, Equivalent ((P.map (circleTails n)).map (F n)) (R.map (stubWithInteger p n))) ∧
        ∀ V, commonTailValue P circleTails V → ∃ c, ∀ᵐ X ∂P, V X = c) ∧
    ∀ Q : Measure ((PlaneRay × PlaneRay) × ℤ), Q ≪ R → IsProbabilityMeasure Q →
      ∀ V, commonTailValue Q (stubWithInteger p) V → ∃ c, ∀ᵐ x ∂Q, V x = c := by
  sorry

/-- The uniqueness statement is on a fiber with both winding
statistics held fixed. Dilation acts on the pair in the same chart. -/
theorem n77_0 (p : PairParameters) (hp : p.good) :
    (∀ j P Q, fixedEnds p j P → fixedEnds p j Q → P = Q) ∧
    (∀ j P, fixedEnds p j P →
      j.1 = j.2 ∧ P = canonicalPair p j.1 ∧
      (∀ a > 0, P.map (fun x => (x.1.map (dilation a),x.2.map (dilation a))) = P) ∧
      ∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c) ∧
    (∀ β, fixedEnds p (β,β) (canonicalPair p β)) := by
  sorry

end IGBlueprint
