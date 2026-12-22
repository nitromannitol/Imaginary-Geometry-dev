import IGBlueprint.Lib.N29_8FinSmp
import IGBlueprint.Lib.N29_8GeoDef
import IGBlueprint.Lib.N29_7FinSlit

/-!
# Node 29.8: the statements between the parts of the proof

* `Res`, `Banks`: at a fixed time, the field given the first ray and the past of the second ray. The residual `D`
  is a free field with zero boundary values off both, and at the sides of the second ray the mean has the values
  of the mean of the second ray (part B).
* `FibreData`, `FibreGraph`: the same for a fixed first ray, and the graph statement in one lens.
* `PlaneGraphs`: the graph statement in the plane, for all lenses at once.
* `ProperGraphs`: the clause of 29.8 on proper domains.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real Complex

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N22_1Fin (rayCode)
open IGBlueprint.Lib.N29_8Geo (Pair)

/-- The complement of the ray `a` and of the past of the ray `b` up to `t`. -/
def off (a b : PlaneRay) (t : ℝ) : Set ℂ := slit a \ b.trace t

/-- At the sides of the past of `b` a mean `J` has the values of the mean of `b`, for the angle `φ`. -/
def BankLim (p : Seed) (φ : ℝ) (a b : PlaneRay) (t : ℝ) (J : ℂ → ℝ) : Prop :=
  ∀ θ ρ : ℝ, 0 < ρ → (∀ v ∈ H ∩ ball (θ : ℂ) ρ, Complex.exp (Psi b t v) ∈ off a b t) →
    Tendsto (fun v => J (Complex.exp (Psi b t v)) - (b.extMean p t (Complex.exp (Psi b t v)) - φ * p.σ)) (𝓝[H] (θ : ℂ)) (𝓝 0)

/-- The residual of the grounded field given the first ray and the past of the second one. The information contains
the mean `gr p h j x - D x`. -/
structure Res {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (p : Seed) (θ : Fin 2 → ℝ) (h : Ω → PlaneField)
    (e : Ω → Fin 2 → PlaneRay) (j : Ω → Fin 2 → ℤ) (t : ℝ) (D : Ω → PlaneField) : Prop where
  meas : AEMeasurable D P
  green : GreenGiven P (readSigma P fun x => ((rayCode (e x 0), rayCode ((nu e j x).absolute t)), gr p h j x - D x)) D
    (fun _ => 0) (fun x => off (e x 0) (nu e j x) t)
  harm : ∀ᵐ x ∂P, HarmonicDist (gr p h j x - D x) (off (e x 0) (nu e j x) t)
  bank : ∀ᵐ x ∂P, BankLim p (θ 1) (e x 0) (nu e j x) t (hvalue (gr p h j x - D x))

/-- **Part B.** -/
def Banks : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}, Smp P p θ h γ e j →
    ∀ t : ℝ, ∃ D, Res P p θ h e j t D

/-- The data for a fixed first ray `a`: the random second ray `b`, the grounded field `g`, the residuals `D`. -/
structure FibreData {Ω : Type} [MeasurableSpace Ω] (κ : Measure Ω) (p : Seed) (θ φ : ℝ) (a : PlaneRay)
    (b : Ω → PlaneRay) (g : Ω → PlaneField) (D : ℚ → Ω → PlaneField) : Prop where
  prob : IsProbabilityMeasure κ
  std : N22_1Fin.StdAe κ
  clean : Clean a
  meas_b : AEMeasurable b κ
  meas_g : AEMeasurable g κ
  meas_D : ∀ t, AEMeasurable (D t) κ
  pair : ∀ᵐ x ∂κ, Pair p θ φ a (b x)
  law : ∀ l : Lens, l.based p θ a.sequence →
    HasLawOn κ (fun x => l.field p φ (g x)) (coneHeights p ((φ - θ) * p.σ)).law
  green : ∀ t : ℚ, GreenGiven κ (readSigma κ fun x => (rayCode ((b x).absolute t), g x - D t x)) (D t) (fun _ => 0)
    (fun x => off a (b x) t)
  harm : ∀ t : ℚ, ∀ᵐ x ∂κ, HarmonicDist (g x - D t x) (off a (b x) t)
  bank : ∀ t : ℚ, ∀ᵐ x ∂κ, BankLim p φ a (b x) t (hvalue (g x - D t x))

/-- **Part C, one fibre and one lens.** -/
def FibreGraph : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} {p : Seed} {θ φ : ℝ} {a : PlaneRay}
  {b : Ω → PlaneRay} {g : Ω → PlaneField} {D : ℚ → Ω → PlaneField}, p.good → p.q < 4 → φ - θ ∈ Ioo 0 (p.r / p.σ) →
    FibreData κ p θ φ a b g D → ∀ l : Lens, l.based p θ a.sequence → l.scaled →
      ∀ᵐ x ∂κ, l.transit p φ (b x).sequence = graphPath p.q (coneWord p ((φ - θ) * p.σ)) (l.field p φ (g x))

/-- **The graph statement in the plane.** -/
def PlaneGraphs : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω) (θ : Fin 2 → ℝ)
  (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray), p.good → p.q < 4 → conicPair p P θ h γ →
    θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ) → ∀ᵐ x ∂P, ∀ l : Lens, l.based p (θ 0) (γ x 0).ground → l.scaled →
      l.transit p (θ 1) ((γ x 0).companion (γ x 1)) =
        graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ)) (l.field p (θ 1) ((γ x 0).groundField p (h x)))

/-- **The clause of 29.8 on proper domains.** -/
def ProperGraphs : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω) (θ : Fin 2 → ℝ)
  (γ : Ω → Fin 2 → Ray) (U : Window) (m : ℂ → ℝ) (h : Ω → Fld U), p.good → p.q < 4 → properData U m →
    RayFamily (.proper U m) p P (fun _ => 0) θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ) →
      ∀ᵐ x ∂P, properLensGraph p (θ 0) (θ 1) (h x) (γ x 0) (γ x 1)

end IGBlueprint.Lib.N29_8Fin
