import IGBlueprint.Lib.PrintedP5LineDefs
import IGBlueprint.Lib.N25_3
import IGBlueprint.Lib.N30_2FinBank

/-!
# IG IV, Theorem 1.7: three lemmas about two lines

The union of two local sets, the passage of the values on a line to a larger set, and the continuity of the Green
covariance when a wall grows or a domain grows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

/-! ## The union of two local sets

The union itself is the second clause of 25.3. -/

/-- Two sets read from the field and from two further samples, the second of which is independent of the field and of
the first, are independent given the field. -/
theorem independentOver_two {Ω G Z : Type} [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace Z]
    {b : Background} (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → Fld b.U} {γ : Ω → G} {ζ : Ω → Z}
    (hh : AEMeasurable h P) (hγ : AEMeasurable γ P) (hζ : AEMeasurable ζ P)
    (hi : IndepFun (fun x => (h x, γ x)) ζ P)
    (F : Fld b.U × G → Window) (F' : Fld b.U × Z → Window) (hF : Measurable F) (hF' : Measurable F')
    (A : Ω → Fin 2 → Window)
    (h0 : ∀ᵐ x ∂P, A x 0 = F (h x, γ x)) (h1 : ∀ᵐ x ∂P, A x 1 = F' (h x, ζ x)) :
    IndependentOver P h A := by
  sorry

/-- The converse half of 25.3 with its mean, on the original probability space. In the plane the field is taken modulo
whole turns. -/
theorem exists_localMean {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {b : Background} (hb : b.valid) (ht : b.U = ⊤ → ∃ r > 0, b.gauge = .turns r)
    {h : Ω → Fld b.U} (hh : HasLawOn P h b.law)
    {A : Ω → Window} (hA : AEMeasurable A P) (hal : ∀ᵐ x ∂P, b.allowed (A x))
    (hc : Containment b P h A) :
    ∃ (D : Ω → Window) (M : Ω → Fld b.U), Measurable D ∧ A =ᵐ[P] D ∧ LocalMean b P h D M := by
  sorry

/-! ## The values on a line pass to a larger set -/

/-- If the mean of the first set, a closed connected line, has the flow line values on an arc of it, then the mean of a
larger set has these values with the larger set in place of the line. -/
theorem offLine_larger (p : Seed) {Ω : Type} (G₁ G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hg : G₁ ≤ G) (ha : G ≤ mΩ)
    {b : Background} {h M₁ M : Ω → Fld b.U} {A B : Ω → Window} (hh : AEMeasurable h P)
    (hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U)
    (hm₁ : letI := mΩ; SplitMean b P G₁ h A M₁) (hm : letI := mΩ; SplitMean b P G h B M)
    {K : Ω → Set ℂ} (hKcl : ∀ x, IsClosed (K x)) (hKc : ∀ x, IsPreconnected (K x))
    (hKm : ∀ (z : ℂ) (t : ℝ), MeasurableSet[G₁] {x | Disjoint (Metric.closedBall z t) (K x)})
    (hKA : ∀ᵐ x ∂P, b.wall (A x) = K x) :
    ∀ᵐ x ∂P, ∀ (a : OffRay) (J : Set ℝ) (v c : ℝ) (K₂ : Set ℂ),
      (∀ t ∈ J, a.pos t ∈ K x) → K x ⊆ K₂ → points (B x) = points b.U \ K₂ →
      offLine p a J v c (K x) (M₁ x) → offLine p a J v c K₂ (M x) := by
  sorry

/-! ## The Green covariance -/

/-- Finitely many increasing connected walls: the covariance off the first `n` pieces tends to the covariance off the
closure of all of them. Nothing is assumed about the limit points. -/
theorem greenCov_walls_tendsto {ι : Type} [Finite ι] [Nonempty ι] (D : Window) (hD : Greenian D ∨ D = ⊤)
    (K : ι → ℕ → Set ℂ) (hcl : ∀ i n, IsClosed (K i n)) (hco : ∀ i n, IsConnected (K i n))
    (hnt : ∀ i, (K i 0).Nontrivial) (hm : ∀ i, Monotone (K i))
    (φ : Test D) :
    Tendsto (fun n => greenCov (points D \ ⋃ i, K i n) φ φ) atTop
      (𝓝 (greenCov (points D \ closure (⋃ i, ⋃ n, K i n)) φ φ)) := by
  sorry

/-- Increasing domains. In the plane all of them miss one closed connected set with two points. -/
theorem greenCov_domains_tendsto (D : Window) (hD : Greenian D ∨ D = ⊤) (V : ℕ → Set ℂ)
    (ho : ∀ n, IsOpen (V n)) (hm : Monotone V) (hs : ∀ n, V n ⊆ points D)
    (hC : D = ⊤ → ∃ C : Set ℂ, IsClosed C ∧ IsConnected C ∧ C.Nontrivial ∧ Disjoint (⋃ n, V n) C)
    (φ : Test D) :
    Tendsto (fun n => greenCov (V n) φ φ) atTop (𝓝 (greenCov (⋃ n, V n) φ φ)) := by
  sorry

end IGBlueprint.PrintedIV
