import IGBlueprint.S79Gaussian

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

theorem n80_1 (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) :
    (∃ c s₀, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
      let K := pt ⁻¹' I.fill
      let U := win (pt ⁻¹' M.region)
      |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time ∧
      Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' K) ≤ 8*Real.exp (-I.modulus) ∧
      ENNReal.ofReal I.modulus =
        sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ v = greenEnergy U ν}) ∧
    (∀ (C : ℝ → AnnularCut) (a b : ℝ),
      (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) →
      (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) →
      annClockLaw M C a b ∧
        ∀ E ⊆ Icc a b, volume E = 0 → volume ((fun t => (C t).modulus) '' E) = 0) ∧
    ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)),
        ∀ᵐ h ∂I.gaussian p,
          let J := I.unselectedGrowth p s h
          let B := (I.experiment p h).1.map (I.logPoint ∘ value)
          J.separated ∧ J.stub.finish ∉ I.fill ∧ (B.times J.stub.finish).encard = 1 := by
  sorry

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

theorem n80_2 (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good)
    (a : ℝ) (ha : a ∈ Ioo 0 1) :
    let L := Real.log a⁻¹
    ∃ s₀ > L, ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      s₀ ≤ I.modulus → testCircle I a →
      NormalAt ((I.gaussian p).map (fixedCircle p I a))
        (L*I.slope p) (L-L^2/I.modulus) ∧
      (∀ s ∈ Ioo s₀ I.modulus,
        (∀ᵐ J ∂I.growthLaw p s, testCircle J a ∧ J.separated) →
        NormalAt ((I.growthLaw p s).map (fun J => J.slope p-I.slope p)) 0
          (s⁻¹-I.modulus⁻¹)) ∧
      ∀ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) →
        (∀ᵐ h ∂I.gaussian p, I.growthCut (I.experiment p h).1 (F h).modulus (F h) ∧
          (F h).modulus ∈ Icc (I.modulus-2) I.modulus ∧ testCircle (F h) a) →
        Conditional (I.gaussian p) F id
          (fun J R => HasLawOn R (restrictField J.window) (J.gaussian p)) →
        2 < I.modulus →
        (∫ h, ((F h).slope p-I.slope p)^2 ∂I.gaussian p) ≤
          (I.modulus-2)⁻¹-I.modulus⁻¹ := by
  sorry

theorem n80_3 (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) :
    ∃ s₀, ∀ a b C : ℝ, s₀ ≤ a → a ≤ b → 0 ≤ C →
      ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut,
        I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b →
        |I.slope p| ≤ C → ε ≤ I.successProbability p := by
  sorry

end IGBlueprint
