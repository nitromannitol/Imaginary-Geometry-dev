import IGBlueprint.Lib.N78_McoCon
import InteractingSLE.GFF.LocalSets.PointVariance
import InteractingSLE.Foundations.Brownian.Existence
import InteractingSLE.Foundations.Brownian.Harmonic

/-!
# Node 78.1, the Markov step: the parts of `JoinReadStep`

Two copies `h`, `h'` of the field with the same two records have the same joint mean. The difference `d` of the two means is harmonic off the two sets. Take
a Brownian motion from a point `x` and stop it at levels of the distances to the two sets. Along these times `d` is bounded in `L²` and converges; the
fluctuations `h - T₁`, `h - M`, averaged over balls comparable with the distance, tend weakly to `0`. So the limit is `0`, and `d x = 0`.

* `GreenStep`: the variance of these averages is bounded, and their covariances tend to `0` at an attached set (deterministic).
* `FluctStep`: averages of `h - T` at places read from the record and an independent variable: second moments, and weak limit `0`.
* `ApproachStep`: a Brownian path which leaves `U₁ ∩ U₂` outside `U₁` is at last not much nearer to the complement of `U₂` than to that of `U₁`.
* `OrthStep`: the values of a harmonic function at two exit times are a martingale (in the form of one integral). Proved in `N78_MseOrt`.

`joinRead_of` in `N78_MsePth`: these give `JoinReadStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Kern)
open InteractingSLE (IsPlanarBrownian exitTime exitPoint)
open InteractingSLE.GFF (bumpTest bumpMass)

/-- The distance to the complement. -/
def room (U : Set ℂ) (z : ℂ) : ℝ := infDist z Uᶜ

open scoped Classical in
/-- The average over the ball of radius `r` at `y`, as a test function (`0` if the ball is not in the half-plane). -/
def tst (y : ℂ) (r : ℝ) : HTest :=
  if h : 0 < r ∧ closedBall y r ⊆ points hWin then (r ^ 2 * bumpMass)⁻¹ • (bumpTest y h.1 h.2 : HTest) else 0

/-- The complement on the sphere is connected. -/
def Att (U : Set ℂ) : Prop := IsConnected ((pt '' U)ᶜ)

/-- **Open** (deterministic). Averages over balls comparable with the distance to an attached set. -/
def GreenStep : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ U : Set ℂ, IsOpen U → U ⊆ H → Att U →
    (∀ (y : ℂ) (r : ℝ), 0 < r → closedBall y r ⊆ U → c * room U y ≤ r → greenCov U (tst y r) (tst y r) ≤ C) ∧
    ∀ (y : ℂ) (r : ℝ), 0 < r → closedBall y r ⊆ U → ∀ p ∉ U, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (z : ℂ) (s : ℝ), 0 < s → closedBall z s ⊆ U → c * room U z ≤ s → dist z p < δ → |greenCov U (tst y r) (tst z s)| ≤ ε

/-- **Open.** The averages of `h - T` at places read from the record and an independent variable. `η`, `ξ` are the field and this variable, on any space. -/
def FluctStep : Prop :=
  ∀ (q : ℝ) (w : Word), flowing q → ∀ {Y : Type} [MeasurableSpace Y] (F : HField → Y) (S : Y → Set ℂ) (T : HField → HField), Measurable F →
    Kern (w.field q) F S T → ∀ {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] (W : Measure Ω) (Q : Measure Ξ) [IsProbabilityMeasure W]
    [IsProbabilityMeasure Q] (η : Ξ → HField) (ξ : Ξ → Ω), Measurable η → Measurable ξ → Q.map (fun x => (η x, ξ x)) = (w.field q).prod W →
    ∀ (y : ℕ → Y × Ω → ℂ) (r : ℕ → Y × Ω → ℝ) (B : ℕ → Set (Y × Ω)) (C : ℝ), 0 ≤ C → (∀ n, Measurable (y n)) → (∀ n, Measurable (r n)) →
    (∀ n, MeasurableSet (B n)) →
    (∀ᵐ x ∂Q, ∀ n, (F (η x), ξ x) ∈ B n → 0 < r n (F (η x), ξ x) ∧
      closedBall (y n (F (η x), ξ x)) (r n (F (η x), ξ x)) ⊆ H \ S (F (η x)) ∧
      greenCov (H \ S (F (η x))) (tst (y n (F (η x), ξ x)) (r n (F (η x), ξ x))) (tst (y n (F (η x), ξ x)) (r n (F (η x), ξ x))) ≤ C) →
    (∀ᵐ x ∂Q, ∀ i, (F (η x), ξ x) ∈ B i → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (F (η x), ξ x) ∈ B n →
      |greenCov (H \ S (F (η x))) (tst (y i (F (η x), ξ x)) (r i (F (η x), ξ x))) (tst (y n (F (η x), ξ x)) (r n (F (η x), ξ x)))| ≤ ε) →
    let K := fun (n : ℕ) (x : Ξ) => {x | (F (η x), ξ x) ∈ B n}.indicator
      (fun x => (η x - T (η x)) (tst (y n (F (η x), ξ x)) (r n (F (η x), ξ x)))) x
    (∀ n, MemLp (K n) 2 Q ∧ ∫ x, K n x ^ 2 ∂Q ≤ C) ∧
      ∀ X : Ξ → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * K n x ∂Q) atTop (𝓝 0)

/-- **Open.** A Brownian path which leaves `U₁ ∩ U₂` outside `U₁`. -/
def ApproachStep : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ U₁ U₂ : Set ℂ, IsOpen U₁ → IsOpen U₂ → U₁ ⊆ H → U₂ ⊆ H → Att U₁ → Att U₂ →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (W : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ℂ), IsPlanarBrownian 𝓕 Z W →
      ∀ x ∈ U₁ ∩ U₂, (∀ ω, Z 0 ω = x) → ∀ᵐ ω ∂W, exitPoint (U₁ ∩ U₂) (Z · ω) ∉ U₁ →
        ∃ t : ℝ≥0, (t : ℝ≥0∞) < exitTime (U₁ ∩ U₂) (Z · ω) ∧
          ∀ s : ℝ≥0, t ≤ s → (s : ℝ≥0∞) < exitTime (U₁ ∩ U₂) (Z · ω) → c * room U₁ (Z s ω) ≤ room U₂ (Z s ω)

/-- A harmonic function at the exit times from two bounded open sets, one in the other. -/
def OrthStep : Prop :=
  ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (W : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ℂ), IsPlanarBrownian 𝓕 Z W →
    ∀ (x : ℂ), (∀ ω, Z 0 ω = x) → ∀ (A B V : Set ℂ) (u : ℂ → ℝ), IsOpen A → IsOpen B → IsOpen V → x ∈ A → A ⊆ B →
      Bornology.IsBounded B → closure B ⊆ V → Harmonic V u →
        ∫ ω, u (exitPoint A (Z · ω)) * u (exitPoint B (Z · ω)) ∂W = ∫ ω, u (exitPoint A (Z · ω)) ^ 2 ∂W

/-- Two copies of the field with the same records have the same joint mean off the sets. -/
def CopyStep : Prop :=
  ∀ (q : ℝ) (w : Word) {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] (F₁ : HField → Y₁) (F₂ : HField → Y₂) (S₁ : Y₁ → Set ℂ)
    (S₂ : Y₂ → Set ℂ) (T₁ T₂ M : HField → HField), flowing q → Measurable F₁ → Measurable F₂ → Measurable M →
    Kern (w.field q) F₁ S₁ T₁ → Kern (w.field q) F₂ S₂ T₂ →
    (∀ᵐ h ∂w.field q, N78_Mco.Attached (S₁ (F₁ h)) ∧ N78_Mco.Attached (S₂ (F₂ h))) →
    Kern (w.field q) (fun h => ((F₁ h, F₂ h), M h)) (fun y => S₁ y.1.1 ∪ S₂ y.1.2) M →
    ∀ (Q : Measure (HField × HField)) [IsProbabilityMeasure Q], Q.map Prod.fst = w.field q → Q.map Prod.snd = w.field q →
      (∀ᵐ x ∂Q, H \ S₁ (F₁ x.1) = H \ S₁ (F₁ x.2) ∧ H \ S₂ (F₂ x.1) = H \ S₂ (F₂ x.2) ∧ T₁ x.1 = T₁ x.2 ∧ T₂ x.1 = T₂ x.2) →
      ∀ᵐ x ∂Q, ∀ φ : HTest, tsupport φ ⊆ H \ (S₁ (F₁ x.1) ∪ S₂ (F₂ x.1)) → M x.1 φ = M x.2 φ

end IGBlueprint.Lib.N78_Mse
