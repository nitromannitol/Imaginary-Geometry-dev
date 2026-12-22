import IGBlueprint.Lib.N39_2FinAsm

/-!
# Node 39.3: the separate steps

The field on the ring `A` is `h`, the obstacle is `E`, the fork is `J`, the plateau of the obstacle is `g` (one near `E`, of small energy
in the ring `O`).

* `cost g J = ∫ |∇g|² lam J`, where `lam J w` grows like `log² (1 / dist (w, J))`. It is small on average (`EnergyStep`).
* `TraceStep`: if `cost g J` is small, then `g < 1/2` on `J`, and the past of the fork hardly changes the variance of tests supported
  where `g = 1`.
* `ForkStep`: the conditional law of the field given the fork (node 25.1 for two stopped rays). `TestStep`: the test sees the same fork
  in the ring without `E`, if the fork stays off `E`.
* `GaussStep`: a finite vector of tests near `E` is near a prescribed point with about the free probability, also on the event of a
  good fork, with a constant which does not depend on the dimension.
* `CMStep`: Cameron and Martin for a shift which is only given by its dual bound.
* `LimStep`: on a compact window off `E`, the field pinned near zero in finitely many coordinates is close to the field on `A \ E`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N39_2Fin (tst pick)

/-- The weight `(n + 1)²`, where `n` counts the `k ≥ 1` with a point of `J` nearer than `2⁻ᵏ`. -/
def lam (J : Set ℂ) (w : ℂ) : ℝ≥0∞ := 1 + ∑' k : ℕ, if ∃ v ∈ J, ‖w - v‖ < (1 / 2 : ℝ) ^ (k + 1) then (2 * k + 3 : ℝ≥0∞) else 0

/-- The energy density of `g`, integrated against the weight of `J`. -/
def cost (g : ℂ → ℝ) (J : Set ℂ) : ℝ≥0∞ := ∫⁻ w, ‖fderiv ℝ g w‖ₑ ^ 2 * lam J w

/-- The cost of a record. -/
def rcost (g : ℂ → ℝ) (x : TrialRecord) : ℝ≥0∞ := x.2.elim 0 fun a => cost g a.union

/-- **The mean cost of a good fork.** -/
def EnergyStep : Prop :=
  ∀ d : AnnularTrial, d.onePoint → ∃ C : ℝ, 0 < C ∧ ∀ g : ℂ → ℝ, smooth g → HasCompactSupport g →
    Measurable (rcost g) ∧ ∫⁻ x in d.good, rcost g x ∂d.trial ∅ 0 ≤ ENNReal.ofReal C * ∫⁻ w, ‖fderiv ℝ g w‖ₑ ^ 2

/-- A combination of tests. -/
def cmb {D : Window} {m : ℕ} (ψ : Fin m → Test D) (u : Fin m → ℝ) : Test D := ∑ i, u i • ψ i

/-- **A fork of small cost.** -/
def TraceStep : Prop :=
  ∀ V A O : RingDomain, V.fits A → A.fits O → ∃ c : ℝ, 0 < c ∧
    ∀ g : ℂ → ℝ, smooth g → HasCompactSupport g → tsupport g ⊆ points O.base →
    ∀ J : Set ℂ, IsCompact J → J.Nonempty → J ⊆ points V.base → cost g J ≤ ENNReal.ofReal c →
      (∀ x ∈ J, g x < 1 / 2) ∧
      ∀ (m : ℕ) (ψ : Fin m → Test A.base) (N : Set ℂ), IsOpen N → EqOn g (fun _ => 1) N → (∀ i, tsupport (ψ i) ⊆ N) →
        (∀ u, greenCov (points A.base) (cmb ψ u) (cmb ψ u) ≤ ∑ i, u i ^ 2) →
        ∑ i, (greenCov (points A.base) (ψ i) (ψ i) - greenCov (points A.base \ J) (ψ i) (ψ i)) ≤ 1 / 8

/-- **The field given the fork.** The events on forks which are used have to be measurable. -/
def ForkStep : Prop :=
  ∀ (θ : ℝ) (d : AnnularTrial), d.setup θ → ∀ z ∈ d.seeds, ∀ S : Set Fork, MeasurableSet S →
    (∀ a ∈ S, (z, some a) ∈ d.geometric) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → Fld d.A.base) (X : Type) (_ : MeasurableSpace X)
      (F : Ω → X) (K : X → Measure (Fld d.A.base)) (C : Set X),
      IsProbabilityMeasure P ∧ HasLawOn P h (gffLaw d.A.base 0) ∧ Given P F h K ∧ MeasurableSet C ∧
      (∀ᵐ x ∂P, F x ∈ C ↔ ∃ a ∈ S, tst d.observe d.V.base z (h x) = some a) ∧
      ∀ᵐ x ∂P, F x ∈ C → ∃ a ∈ S, tst d.observe d.V.base z (h x) = some a ∧ IsCompact a.union ∧ a.union.Nonempty ∧
        ∃ M : Fld d.A.base, ∀ φ : Test d.A.base,
          ∫ T, cis (T φ) ∂K (F x) = charGaussian (M φ) (greenCov (points d.A.base \ a.union) φ φ)

/-- The test which uses only the first `n + 1` buffered windows. -/
def tstn (ob : ℂ × Patch → Option Fork) {B : Window} (W : Window) (n : ℕ) (z : ℂ) (h : Fld B) : Option Fork :=
  pick fun i => if i ≤ n then ob (z, ⟨AnnularTrial.buffered W i, restrictField (AnnularTrial.buffered W i) h⟩) else none

/-- **The test off the obstacle sees the same fork.** -/
def TestStep : Prop :=
  ∀ (θ : ℝ) (d : AnnularTrial), d.setup θ → ∀ z ∈ d.seeds, ∀ E : Set ℂ, IsCompact E → ∀ n : ℕ,
    ∀ᵐ h ∂gffLaw d.A.base 0, ∀ a, tst d.observe d.V.base z h = some a →
      a.union ⊆ points (AnnularTrial.buffered (win (points d.V.base \ E)) n) →
      tstn d.observe (win (points d.V.base \ E)) n z h = some a

/-- The vector of the values at finitely many tests. -/
def ev {D : Window} {m : ℕ} (ψ : Fin m → Test D) (h : Fld D) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i => h (ψ i)

/-- The standard Gaussian probability of a ball around zero. -/
def gb (m : ℕ) (r : ℝ) : ℝ≥0∞ := stdGaussian (EuclideanSpace ℝ (Fin m)) (closedBall 0 r)

/-- **A finite vector near a prescribed point.** The constant does not depend on the dimension. -/
def GaussStep : Prop :=
  ∀ a L : ℝ, 0 < a → 0 ≤ L → ∃ c : ℝ, 0 < c ∧
    ∀ (D : Window), Bornology.IsBounded (points D) → ∀ (m : ℕ) (ψ : Fin m → Test D),
      (∀ u, greenCov (points D) (cmb ψ u) (cmb ψ u) ≤ ∑ i, u i ^ 2) →
      (∀ u, 7 / 8 * ∑ i, u i ^ 2 ≤ greenCov (points D) (cmb ψ u) (cmb ψ u)) →
    ∀ {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) (h : Ω → Fld D) (F : Ω → X)
      (K : X → Measure (Fld D)) (C : Set X), IsProbabilityMeasure P → HasLawOn P h (gffLaw D 0) → Given P F h K →
      MeasurableSet C → ENNReal.ofReal a ≤ P {x | F x ∈ C} →
      (∀ᵐ x ∂P, F x ∈ C → ∃ (W : Window) (M : Fld D), W ≤ D ∧
        (∀ φ : Test D, ∫ T, cis (T φ) ∂K (F x) = charGaussian (M φ) (greenCov (points W) φ φ)) ∧
        ∑ i, (greenCov (points D) (ψ i) (ψ i) - greenCov (points W) (ψ i) (ψ i)) ≤ 1 / 8) →
      ∀ x₀ : EuclideanSpace ℝ (Fin m), ‖x₀‖ ≤ L → ∀ r : ℝ, 0 < r → r ≤ 1 →
        ENNReal.ofReal c * gb m r ≤ P {x | F x ∈ C ∧ ev ψ (h x) ∈ closedBall x₀ r}

/-- The dual bound for a shift. -/
def Dual (D : Window) (f : ℂ → ℝ) (L : ℝ) : Prop :=
  LocallyIntegrableOn f (points D) ∧ ∀ φ : Test D, (∫ z, f z * φ z) ^ 2 ≤ L ^ 2 * greenCov (points D) φ φ

/-- **Cameron and Martin**, for a shift with a dual bound. -/
def CMStep : Prop :=
  ∀ D : Window, Bornology.IsBounded (points D) → (points D).Nonempty → ∀ (f : ℂ → ℝ) (L : ℝ), Dual D f L →
    gffLaw D f ≪ gffLaw D 0 ∧
    ∀ S B : Set (Fld D), MeasurableSet S → MeasurableSet B → S ⊆ B →
      gffLaw D 0 S ^ 2 ≤ ENNReal.ofReal (Real.exp (L ^ 2)) * gffLaw D f S * gffLaw D (-f) B

/-- **The field pinned in finitely many coordinates.** -/
def LimStep : Prop :=
  ∀ (D : Window) (E N : Set ℂ) (U : Window), Bornology.IsBounded (points D) → IsCompact E → IsOpen N → E ⊆ N →
    IsCompact (closure (points U)) → closure (points U) ⊆ points D \ E → (points U).Nonempty → ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (X : Fld D → EuclideanSpace ℝ (Fin m)) (ψ : ℕ → Fin m → Test D) (r : ℝ),
      0 < r ∧ r ≤ 1 ∧ Measurable X ∧ (gffLaw D 0).map X = stdGaussian (EuclideanSpace ℝ (Fin m)) ∧
      (∀ j i, tsupport (ψ j i) ⊆ N) ∧
      (∀ j u, greenCov (points D) (cmb (ψ j) u) (cmb (ψ j) u) ≤ ∑ i, u i ^ 2) ∧
      (∀ j u, 7 / 8 * ∑ i, u i ^ 2 ≤ greenCov (points D) (cmb (ψ j) u) (cmb (ψ j) u)) ∧
      (∀ i, Tendsto (fun p : ℕ × ℕ => greenCov (points D) (ψ p.1 i - ψ p.2 i) (ψ p.1 i - ψ p.2 i)) atTop (𝓝 0)) ∧
      (∀ h y, Tendsto (fun j => ev (ψ j) h) atTop (𝓝 y) → X h = y) ∧
      (∀ᵐ h ∂gffLaw D 0, ∃ y, Tendsto (fun j => ev (ψ j) h) atTop (𝓝 y)) ∧
      ∀ f : ℂ → ℝ, LocallyIntegrableOn f (points D) → ∀ Q : Set (Fld U), MeasurableSet Q →
        gffLaw D 0 {h | restrictField U h + regular U f ∈ Q ∧ X h ∈ closedBall 0 r} ≤
          (gffLaw (win (points D \ E)) f {k | restrictField U k ∈ Q} + ENNReal.ofReal ε) * gb m r

end IGBlueprint.Lib.N39_3Fin
