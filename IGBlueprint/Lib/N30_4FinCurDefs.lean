import IGBlueprint.Lib.N30_4FinDefs
import IGBlueprint.Lib.N25_1FinRays

/-!
# Node 30.4: the steps of the continuation at a current cut (`CurrentStarts`)

`RingAc`, `OwnLocal`: a Green field on two regions separated by a ring, and a map whose conditional means only change inside
a ball. `OwnStops`: the continuation of one ray at its own optional times. `StartsMeas`: the set of the good times is
measurable. `CutRead`: whether the own cuts of a run come before a time is read from the own past and the field near the
other observed pieces. Each is a `def … : Prop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint

/-- **Two regions separated by a ring.** The law of a Green field on both regions is absolutely continuous with respect to
the product of its laws on the two regions. The tests are those of `U`, the Green form is that of `W`, which can have holes. -/
def RingAc : Prop :=
  ∀ (U W : Window) (M : Fld U) (μ : Measure (Fld U)), IsProbabilityMeasure μ → W ≤ U →
    LQGMetric.ZBAdmissible W →
    (∀ φ : Test U, ∫ h, cis (h φ) ∂μ = charGaussian (M φ) (greenCov (points W) φ φ)) →
    ∀ (c : ℂ) (s t : ℝ), s < t → ∀ B O : Window, B ≤ U → O ≤ U → points B ⊆ Metric.closedBall c s →
      Disjoint (points O) (Metric.ball c t) →
      μ.map (fun h => (restrictField B h, restrictField O h)) ≪
        (μ.map (restrictField B)).prod (μ.map (restrictField O))

/-- **An observation inside a ball is local.** The field with law `κ f` given the observation `f` has the Green form of `A f`,
which agrees with `W` off a closed ball. Then the law of the observation given the field only depends on the field on a
neighbourhood `B` of the ball. -/
def OwnLocal : Prop :=
  ∀ (U W : Window) (M₀ : Fld U) (E : Type) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] (ν : Measure E)
    [IsProbabilityMeasure ν] (κ : Kernel E (Fld U)) [IsMarkovKernel κ] (M : E → Fld U) (A : E → Window)
    (c : ℂ) (s t : ℝ) (B : Window) (hB : B ≤ U), W ≤ U → LQGMetric.ZBAdmissible W → HarmonicDist M₀ (points W) →
    (∀ φ : Test U, ∫ h, cis (h φ) ∂(ν.bind κ) = charGaussian (M₀ φ) (greenCov (points W) φ φ)) →
    (∀ᵐ f ∂ν, A f ≤ W ∧ LQGMetric.ZBAdmissible (A f) ∧ points W \ Metric.closedBall c s ⊆ points (A f) ∧
      HarmonicDist (M f) (points (A f)) ∧
      ∀ φ : Test U, ∫ h, cis (h φ) ∂κ f = charGaussian (M f φ) (greenCov (points (A f)) φ φ)) →
    s < t → points U ∩ Metric.ball c t ⊆ points B →
    ∃ κ' : Kernel (Fld B) E, IsMarkovKernel κ' ∧
      (ν ⊗ₘ κ).map Prod.swap = (ν.bind κ) ⊗ₘ (κ'.comap (restrictField B) (N2_3R.measurable_restrictField hB))

variable {n : ℕ}

/-- **The continuation at the own optional times of one ray.** -/
def OwnStops (d : Survey n) : Prop :=
  CapVersion d.p.q (capGraph d.p.q) → d.ordinary → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray), d.samples P h γ → ∀ (i : Fin n) (T : Ω → ℝ), AEMeasurable T P →
    (∀ t : ℝ, Known P (observed fun x => Request.report d.b.U d.z (γ x) [⟨i, .cut t, true⟩] .all) {x | T x < t}) →
    ∀ᵐ x ∂P, Ray.live (around d.b.U (d.z i)) (γ x i) (T x) →
      Starts d.p d.b.U (d.z i) (d.θ i) (γ x i) (h x) (T x)

/-- **The good times form a measurable set** of the ray, the field near the tip, and the time. -/
def StartsMeas (p : Seed) : Prop :=
  CapVersion p.q (capGraph p.q) → p.good → ∀ (U B : Window) (z : ℂ) (θ : ℝ), B ≤ U →
    ∃ S : Set (PlaneRay × Fld B × ℝ), MeasurableSet S ∧
      ∀ (γ : Ray) (h : Fld U), N25_1Fin.Rg p (around U z) γ → ∀ (k : ℕ) (t T : ℝ), t < T →
        T ≤ Ray.endTime (around U z) γ k → (Ray.atClock (around U z) γ t).η t + z ∈ points B →
        (((γ k).absolute T, restrictField B h, t) ∈ S ↔ Starts p U z θ γ h t)

/-- **The own cuts are read from the own past and the field near the other pieces.** The own past from the time `S` on and the
field on `O` are normalized with the integer of the own ray at the time `S`. No request is assumed to be compact. -/
def CutRead (d : Survey n) (m : ℕ) : Prop :=
  d.ordinary → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), d.samples P r.h r.γ →
    Schedule.adapted d.b.U d.z P r.γ r.s .all → ∀ (i : Fin n) (s₀ : ℝ) (k : ℕ) (O : Window), O ≤ d.b.U → ∀ q : ℝ,
    let S := fun x => min s₀ (Ray.endTime (around d.b.U (d.z i)) (r.γ x i) k)
    let N := fun x => Request.origin d.b.U d.z (r.γ x) [⟨i, .cut (S x), true⟩]
    Known P (observed fun x =>
        (Request.report d.b.U d.z (r.γ x) [⟨i, .cut (S x), true⟩, ⟨i, .cut (max q (S x)), true⟩] .all,
          restrictField O (shift (r.h x) (-(N x : ℝ) * d.p.r))))
      {x | S x < q ∧ (∀ j, (r.s x j).label ≠ i → (r.s x j).seen d.b.U d.z (r.γ x) ⊆ points O) ∧
        ∀ j, (r.s x j).label = i → (r.s x j).atCut = .seed ∨ ∃ t < q, (r.s x j).atCut = .cut t}

end IGBlueprint.Lib.N30_4Fin
