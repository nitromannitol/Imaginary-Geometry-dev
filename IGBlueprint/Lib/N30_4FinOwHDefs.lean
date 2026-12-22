import IGBlueprint.Lib.N30_4FinOwSDefs
import IGBlueprint.Lib.N30_4FinCurDec
import IGBlueprint.Lib.N27_3K2Rec

/-!
# Node 30.4: the steps of `OwnReads`

`RandBank`: a centred Green field in a chart which is read from the observation has averages at the bank which tend to zero.
`OwnMean`: at an own stop, cut off at the exit of a level, the field has a mean given an observation which knows the past of
the ray without its integer, and near the banks this mean is the individual mean of the ray. `TipRead`: the chart at the tip
is measurable in the record. `TipMean`: the averages of the individual mean in the chart at the tip tend to the height.
Each is a `def … : Prop`; the assembly is in `N30_4FinOwHAsm.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint N22_1Fin

/-- Charts of the window `V` which are read from an observation with the law `μ`. -/
structure Charts {X : Type} [MeasurableSpace X] (μ : Measure X) (V : Window) (f : X → ℂ → ℂ) : Prop where
  read : ∀ w ∈ points V, Measurable fun y => f y w
  conf : ∀ᵐ y ∂μ, DifferentiableOn ℂ (f y) (points V) ∧ InjOn (f y) (points V)

/-- **A centred Green field in a chart which is read from the observation.** The averages against the bank tests tend to
zero. -/
def RandBank : Prop :=
  ∀ {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P] (U : Window) (F : Ω → X)
    (D : Ω → Fld U) (A : Ω → Window), (U = ⊤ ∨ LQGMetric.ZBAdmissible U) → AEMeasurable F P → AEMeasurable D P →
    (∀ᵐ x ∂P, A x ≤ U ∧ LQGMetric.ZBAdmissible (A x) ∧ (points (A x)).Nonempty) →
    GreenGiven P (readSigma P F) D (fun _ => 0) (points ∘ A) →
    ∀ (r : ℝ) (f : X → ℂ → ℂ), Charts (P.map F) (hCap r) f →
    ∀ (ψ : ℝ → ℝ) (ρ : ℝ), smoothReal ψ → 0 ≤ ρ → ρ < r → tsupport ψ ⊆ Ioo (-ρ) ρ →
    ∀ᵐ x ∂P, bankChart (points (A x)) r (f (F x)) →
      Tendsto (fun n => pullAdd (hCap r) (f (F x)) (fun _ => 0) (D x) (bankTest (hCap r) ψ n)) atTop (𝓝 0)

variable {n : ℕ}

/-- The window without the past of the ray `e` around `z`. -/
def offPast (U : Window) (z : ℂ) (e : PlaneRay) (s : ℝ) : Window := win (points U \ (· + z) '' e.trace s)

/-- **The mean at an own stop**, cut off at the exit of the level `k`. The observation `F` knows the time and the past, with
some integer of the ray. -/
def OwnMean (d : Survey n) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray), d.samples P h γ →
    ∀ (i : Fin n) (T : Ω → ℝ), OwnStop d P γ i T → ∀ k : ℕ,
      let z := d.z i
      let e := fun x => γ x i k
      let s := fun x => min (T x) (Ray.endTime (around d.b.U z) (γ x i) k)
      let A := fun x => offPast d.b.U z (e x) (s x)
      ∃ (X : Type) (_ : MeasurableSpace X) (F : Ω → X) (rd : X → ℝ × PlaneRay) (M : Ω → Fld d.b.U),
        AEMeasurable F P ∧ Measurable rd ∧ AEMeasurable M P ∧
        (∀ᵐ y ∂P.map F, (rd y).2 ∈ Good ∧ (rd y).2.geometricTo (rd y).1) ∧
        (∀ᵐ x ∂P, ∃ N : ℤ, rd (F x) = (s x, ((e x).absolute (s x)).addIndex N)) ∧
        (∀ᵐ x ∂P, LQGMetric.ZBAdmissible (A x) ∧ (points (A x)).Nonempty ∧ (e x).geometricTo (s x) ∧ e x ∈ Good) ∧
        GreenGiven P (readSigma P F) (fun x => h x - M x) (fun _ => 0) (points ∘ A) ∧
        ∀ᵐ x ∂P, HarmonicDist (M x) (points (A x)) ∧ (e x).hasBanks d.p (s x) ∧
          ∀ (f : ℂ → ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ f (halfDisk R) → InjOn f (halfDisk R) →
            MapsTo f (halfDisk R) (points (A x)) →
            (∀ y ∈ Ioo (-R) R, ∃ v, v - z ∈ (e x).trace (s x) ∧ Tendsto f (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 v)) →
            ∀ y ∈ Ioo (-R) R, Tendsto (fun w => hvalue (M x) (f w) - ((e x).mean d.p (s x) (f w - z) - d.θ i * d.p.σ))
              (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)

/-- **The chart at the tip is measurable in the record.** -/
def TipRead (p : Seed) : Prop :=
  ∀ R : ℝ, 0 < R → 8 * R < 1 → ∃ f : ℝ × PlaneRay → ℂ → ℂ, (∀ w ∈ halfDisk (2 * R), Measurable fun r => f r w) ∧
    ∀ r : ℝ × PlaneRay, r.2 ∈ Good → r.2.geometricTo r.1 → ∀ w ∈ halfDisk (2 * R), f r w = r.2.capMap p r.1 R w

/-- **The averages of the individual mean at the tip.** -/
def TipMean (p : Seed) : Prop :=
  p.good → ∀ (e : PlaneRay) (s R : ℝ), e.geometricTo s →
    let o := e.tipChart p s R
    o.valid → o.unforced → Tendsto (fun n => ∫ w, (e.mean p s (e.capMap p s R w) +
      (o.correction p.q p.b w - e.chartTerm p s (e.capMap p s R w)) - o.word.heights p.q o.x) *
        bankTest (hCap (2 * R)) (bumpIn o.interval) n w) atTop (𝓝 0)

end IGBlueprint.Lib.N30_4Fin
