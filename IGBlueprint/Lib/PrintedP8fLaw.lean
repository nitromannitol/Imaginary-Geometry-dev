import IGBlueprint.Lib.PrintedP5LineDefs

/-!
# IG IV, Theorem 1.7: the field given two flow lines from interior points

Statements only. The case of the plain GFF, which is the seed `Seed.flow κ 0 0`. The stopping time
`τ` is one of `η₁` given `η₂`; the field is described given `η₁` up to `τ` and all of `η₂`.

`PairLawStmt` and `PlaneModPLawStmt` are, word for word, the types of the theorems
`printed_flowLines_pair` and `printed_flowLines_planeModP`. They are the hypotheses; nothing about
the law is new here. The two theorems below put them in the words of Theorem 1.7: angles `θᵢ`
(height `θᵢ χ`), no phase, and no `α`, `β` terms.

* `interior_law_domain`: proper domain. The law is a mixture over the two multiples of `2πχ`.
* `interior_law_plane`: the whole plane with the field known modulo `2πχ`. A mixture over the
  multiple of `2πχ` of `η₁` relative to `η₂`; one Gaussian if the two lines have met.

**Less than the print.** The starting points are interior points other than `0` and the domain
contains `0` (the lines are recorded in logarithmic coordinates about `0`; for the plain GFF the point
`0` is not special, but no translation is stated). The values on a line are stated arc by arc, and the
multiple of `2πχ` may depend on the arc. Nothing is asked at meeting points and at the ends. Of `η₂`
the whole line is given. `η₁` is stopped at a size which it attains.

`offLine` takes its own integer on each arc. So the constants in the conclusions do not fix the
relative multiple of `2πχ` of the values on the two lines: the mixtures, and the single Gaussian of
the last part, only say that each line carries flow line values modulo `2πχ` on each arc.
-/

set_option autoImplicit false
-- the binders of the two hypotheses keep the names they have in the theorems
set_option linter.unusedVariables false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

/-- The type of `printed_flowLines_pair`. -/
def PairLawStmt : Prop :=
  ∀ (b : Background) (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (h₀ : 0 ∈ points b.U) (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    (μ : Measure ℝ)
    (hμ : (b.U = ⊤ → HaarPhases (period p.q) p.r μ) ∧ (b.U ≠ ⊤ → μ = Measure.dirac 0)),
    let w₁ := Complex.exp u₁
    let w₂ := Complex.exp u₂
    ∃ F₁ F₂ : Fld b.U × ℝ → OffRay, Measurable F₁ ∧ Measurable F₂ ∧
      (∀ v' : ℝ, OffGraph b p u₁ v' (fun h => F₁ (h, v'))) ∧
      (∀ v' : ℝ, OffGraph b p u₂ v' (fun h => F₂ (h, v'))) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (ζ : Ω → ℝ),
        IsProbabilityMeasure P → HasLawOn P h b.law → HasLawOn P ζ μ → IndepFun h ζ P →
        let a₁ := fun x => F₁ (h x, v₁ + ζ x)
        let a₂ := fun x => F₂ (h x, v₂ + ζ x)
        ∀ τ : Ω → ℝ, RecordStop P (fun x s => ((a₂ x).sample, offPast (a₁ x) s)) τ →
          (∀ᵐ x ∂P, ∃ t : ℝ, 0 ≤ t ∧ (a₁ x).size t = τ x) →
          let H := fun x => ((a₂ x).sample, offStopped (a₁ x) (τ x))
          let K := fun D : (ℚ → Option Curve) × Curve => offWhole D.1 ∪ offHit D.2
          AEMeasurable H P ∧
          ∃ (ν : (ℚ → Option Curve) × Curve → Measure (ℝ × ℝ))
            (M : ((ℚ → Option Curve) × Curve) × ℝ × ℝ → Fld b.U),
            Measurable ν ∧ Measurable M ∧
            (∀ᵐ x ∂P, IsProbabilityMeasure (ν (H x)) ∧
              (b.U ≠ ⊤ → ∀ᵐ c ∂ν (H x),
                (∃ n : ℤ, c.1 = n * period p.q) ∧ ∃ n : ℤ, c.2 = n * period p.q) ∧
              (b.U = ⊤ → ∀ᵐ c ∂ν (H x),
                c.1 ∈ offPhases p ∧ ∃ n : ℤ, c.1 - c.2 = n * period p.q)) ∧
            (∀ᵐ x ∂P, ∀ᵐ c ∂ν (H x),
              offOuter b.U b.m (K (H x)) (M (H x, c)) ∧
              offLine p (a₁ x) (Icc 0 (offTime (a₁ x) (τ x))) v₁ c.1 (K (H x)) (M (H x, c)) ∧
              offLine p (a₂ x) (Ici 0) v₂ c.2 (K (H x)) (M (H x, c))) ∧
            ∀ φ : Test b.U, (b.U = ⊤ → resonant p.r φ) →
              condExp (readSigma P H) P (fun x => cis (h x φ)) =ᵐ[P]
                fun x => ∫ c, charGaussian (M (H x, c) φ)
                  (greenCov (points b.U \ K (H x)) φ φ) ∂ν (H x)

/-- The type of `printed_flowLines_planeModP`. -/
def PlaneModPLawStmt : Prop :=
  ∀ (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ)
    (hp : p.good) (hk : p.q < 4),
    let b := Background.plane (period p.q)
    ∃ F₁ F₂ : Fld b.U → OffRay,
      OffGraph b p u₁ v₁ F₁ ∧ OffGraph b p u₂ v₂ F₂ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → Fld b.U),
        IsProbabilityMeasure P → HasLawOn P g b.law →
        let a₁ := fun x => F₁ (g x)
        let a₂ := fun x => F₂ (g x)
        (∀ τ : Ω → ℝ, RecordStop P (fun x => offPast (a₁ x)) τ →
          (∀ᵐ x ∂P, 0 < τ x ∧ ∃ t : ℝ, 0 ≤ t ∧ (a₁ x).size t = τ x) →
          let H := fun x => offStopped (a₁ x) (τ x)
          AEMeasurable H P ∧
          ∃ M : Curve → Fld b.U, Measurable M ∧
            (∀ᵐ x ∂P, offOuter b.U b.m (offSet (H x)) (M (H x)) ∧
              offLine p (a₁ x) (Icc 0 (offTime (a₁ x) (τ x))) v₁ 0 (offSet (H x)) (M (H x))) ∧
            ∀ φ : Test b.U, resonant (period p.q) φ →
              condExp (readSigma P H) P (fun x => cis (g x φ)) =ᵐ[P]
                fun x => charGaussian (M (H x) φ)
                  (greenCov (points b.U \ offSet (H x)) φ φ)) ∧
        ∀ τ : Ω → ℝ, RecordStop P (fun x s => ((a₂ x).sample, offPast (a₁ x) s)) τ →
          (∀ᵐ x ∂P, ∃ t : ℝ, 0 ≤ t ∧ (a₁ x).size t = τ x) →
          let H := fun x => ((a₂ x).sample, offStopped (a₁ x) (τ x))
          let K := fun D : (ℚ → Option Curve) × Curve => offWhole D.1 ∪ offHit D.2
          AEMeasurable H P ∧
          (∃ (ν : (ℚ → Option Curve) × Curve → Measure ℤ)
            (M : ((ℚ → Option Curve) × Curve) × ℤ → Fld b.U),
            Measurable ν ∧ Measurable M ∧
            (∀ᵐ x ∂P, IsProbabilityMeasure (ν (H x))) ∧
            (∀ᵐ x ∂P, ∀ᵐ k ∂ν (H x),
              offOuter b.U b.m (K (H x)) (M (H x, k)) ∧
              offLine p (a₁ x) (Icc 0 (offTime (a₁ x) (τ x))) v₁ (k * period p.q) (K (H x))
                (M (H x, k)) ∧
              offLine p (a₂ x) (Ici 0) v₂ 0 (K (H x)) (M (H x, k))) ∧
            ∀ φ : Test b.U, resonant (period p.q) φ →
              condExp (readSigma P H) P (fun x => cis (g x φ)) =ᵐ[P]
                fun x => ∫ k, charGaussian (M (H x, k) φ)
                  (greenCov (points b.U \ K (H x)) φ φ) ∂ν (H x)) ∧
          ((∀ᵐ x ∂P, τ x = 0 ∨
              (offSet (offStopped (a₁ x) (τ x)) ∩ offWhole (a₂ x).sample).Nonempty) →
          ∃ M : (ℚ → Option Curve) × Curve → Fld b.U, Measurable M ∧
            (∀ᵐ x ∂P, offOuter b.U b.m (K (H x)) (M (H x)) ∧
              offLine p (a₁ x) (Icc 0 (offTime (a₁ x) (τ x))) v₁ 0 (K (H x)) (M (H x)) ∧
              offLine p (a₂ x) (Ici 0) v₂ 0 (K (H x)) (M (H x))) ∧
            ∀ φ : Test b.U, resonant (period p.q) φ →
              condExp (readSigma P H) P (fun x => cis (g x φ)) =ᵐ[P]
                fun x => charGaussian (M (H x) φ)
                  (greenCov (points b.U \ K (H x)) φ φ))

/-- Proper domain: the field given `η₁` up to `τ` and all of `η₂`, both started inside. -/
theorem interior_law_domain (hpair : PairLawStmt)
    (b : Background) (κ : ℝ) (u₁ u₂ : ℂ) (θ₁ θ₂ : ℝ)
    (hκ : 0 < κ) (hk : κ < 4) (hb : b.fits (Seed.flow κ 0 0)) (hU : b.U ≠ ⊤)
    (h₀ : 0 ∈ points b.U) (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U) :
    let p := Seed.flow κ 0 0
    ∃ F₁ F₂ : Fld b.U → OffRay, Measurable F₁ ∧ Measurable F₂ ∧
      OffGraph b p u₁ (θ₁ * p.σ) F₁ ∧ OffGraph b p u₂ (θ₂ * p.σ) F₂ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U),
        IsProbabilityMeasure P → HasLawOn P h b.law →
        let a₁ := fun x => F₁ (h x)
        let a₂ := fun x => F₂ (h x)
        ∀ τ : Ω → ℝ, RecordStop P (fun x s => ((a₂ x).sample, offPast (a₁ x) s)) τ →
          (∀ᵐ x ∂P, ∃ t : ℝ, 0 ≤ t ∧ (a₁ x).size t = τ x) →
          let H := fun x => ((a₂ x).sample, offStopped (a₁ x) (τ x))
          let K := fun D : (ℚ → Option Curve) × Curve => offWhole D.1 ∪ offHit D.2
          AEMeasurable H P ∧
          ∃ (ν : (ℚ → Option Curve) × Curve → Measure (ℝ × ℝ))
            (M : ((ℚ → Option Curve) × Curve) × ℝ × ℝ → Fld b.U),
            Measurable ν ∧ Measurable M ∧
            (∀ᵐ x ∂P, IsProbabilityMeasure (ν (H x)) ∧
              ∀ᵐ c ∂ν (H x), (∃ n : ℤ, c.1 = n * period κ) ∧ ∃ n : ℤ, c.2 = n * period κ) ∧
            (∀ᵐ x ∂P, ∀ᵐ c ∂ν (H x),
              offOuter b.U b.m (K (H x)) (M (H x, c)) ∧
              offLine p (a₁ x) (Icc 0 (offTime (a₁ x) (τ x))) (θ₁ * p.σ) c.1 (K (H x))
                (M (H x, c)) ∧
              offLine p (a₂ x) (Ici 0) (θ₂ * p.σ) c.2 (K (H x)) (M (H x, c))) ∧
            ∀ φ : Test b.U,
              condExp (readSigma P H) P (fun x => cis (h x φ)) =ᵐ[P]
                fun x => ∫ c, charGaussian (M (H x, c) φ)
                  (greenCov (points b.U \ K (H x)) φ φ) ∂ν (H x) := by
  intro p
  have hgood : p.good := by
    refine ⟨hκ, ?_⟩
    show -2 < 2 - κ + fullTurn * 0 / lam κ
    simp; linarith
  obtain ⟨F₁, F₂, hF₁, hF₂, hG₁, hG₂, H⟩ := hpair b p u₁ u₂ (θ₁ * p.σ) (θ₂ * p.σ) hgood hk hb
    h₀ hu₁ hu₂ (Measure.dirac 0) ⟨fun h => absurd h hU, fun _ => rfl⟩
  refine ⟨fun h => F₁ (h, θ₁ * p.σ), fun h => F₂ (h, θ₂ * p.σ), by fun_prop, by fun_prop,
    hG₁ _, hG₂ _, ?_⟩
  intro Ω _ P h hP hlaw a₁ a₂ τ hτ hτa
  have hz : HasLawOn P (fun _ : Ω => (0 : ℝ)) (Measure.dirac 0) :=
    ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  have key := H P h (fun _ => 0) hP hlaw hz (indepFun_const_right h 0)
  simp only [add_zero] at key
  obtain ⟨hA, ν, M, hν, hM, h1, h2, h3⟩ := key τ hτ hτa
  refine ⟨hA, ν, M, hν, hM, ?_, h2, fun φ => h3 φ (fun h => absurd h hU)⟩
  filter_upwards [h1] with x hx
  exact ⟨hx.1, hx.2.1 hU⟩

/-- The whole plane, field known modulo `2πχ`: the field given `η₁` up to `τ` and all of `η₂`. The
last part is the case of the print, where the lines have met. -/
theorem interior_law_plane (hplane : PlaneModPLawStmt)
    (κ : ℝ) (u₁ u₂ : ℂ) (θ₁ θ₂ : ℝ) (hκ : 0 < κ) (hk : κ < 4) :
    let p := Seed.flow κ 0 0
    let b := Background.plane (period κ)
    ∃ F₁ F₂ : Fld b.U → OffRay,
      OffGraph b p u₁ (θ₁ * p.σ) F₁ ∧ OffGraph b p u₂ (θ₂ * p.σ) F₂ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → Fld b.U),
        IsProbabilityMeasure P → HasLawOn P g b.law →
        let a₁ := fun x => F₁ (g x)
        let a₂ := fun x => F₂ (g x)
        ∀ τ : Ω → ℝ, RecordStop P (fun x s => ((a₂ x).sample, offPast (a₁ x) s)) τ →
          (∀ᵐ x ∂P, ∃ t : ℝ, 0 ≤ t ∧ (a₁ x).size t = τ x) →
          let H := fun x => ((a₂ x).sample, offStopped (a₁ x) (τ x))
          let K := fun D : (ℚ → Option Curve) × Curve => offWhole D.1 ∪ offHit D.2
          AEMeasurable H P ∧
          (∃ (ν : (ℚ → Option Curve) × Curve → Measure ℤ)
            (M : ((ℚ → Option Curve) × Curve) × ℤ → Fld b.U),
            Measurable ν ∧ Measurable M ∧
            (∀ᵐ x ∂P, IsProbabilityMeasure (ν (H x))) ∧
            (∀ᵐ x ∂P, ∀ᵐ k ∂ν (H x),
              offOuter b.U b.m (K (H x)) (M (H x, k)) ∧
              offLine p (a₁ x) (Icc 0 (offTime (a₁ x) (τ x))) (θ₁ * p.σ) (k * period κ) (K (H x))
                (M (H x, k)) ∧
              offLine p (a₂ x) (Ici 0) (θ₂ * p.σ) 0 (K (H x)) (M (H x, k))) ∧
            ∀ φ : Test b.U, resonant (period κ) φ →
              condExp (readSigma P H) P (fun x => cis (g x φ)) =ᵐ[P]
                fun x => ∫ k, charGaussian (M (H x, k) φ)
                  (greenCov (points b.U \ K (H x)) φ φ) ∂ν (H x)) ∧
          ((∀ᵐ x ∂P, τ x = 0 ∨
              (offSet (offStopped (a₁ x) (τ x)) ∩ offWhole (a₂ x).sample).Nonempty) →
          ∃ M : (ℚ → Option Curve) × Curve → Fld b.U, Measurable M ∧
            (∀ᵐ x ∂P, offOuter b.U b.m (K (H x)) (M (H x)) ∧
              offLine p (a₁ x) (Icc 0 (offTime (a₁ x) (τ x))) (θ₁ * p.σ) 0 (K (H x)) (M (H x)) ∧
              offLine p (a₂ x) (Ici 0) (θ₂ * p.σ) 0 (K (H x)) (M (H x))) ∧
            ∀ φ : Test b.U, resonant (period κ) φ →
              condExp (readSigma P H) P (fun x => cis (g x φ)) =ᵐ[P]
                fun x => charGaussian (M (H x) φ)
                  (greenCov (points b.U \ K (H x)) φ φ)) := by
  intro p b
  have hgood : p.good := by
    refine ⟨hκ, ?_⟩
    show -2 < 2 - κ + fullTurn * 0 / lam κ
    simp; linarith
  obtain ⟨F₁, F₂, h1, h2, H⟩ := hplane p u₁ u₂ (θ₁ * p.σ) (θ₂ * p.σ) hgood hk
  exact ⟨F₁, F₂, h1, h2, fun P g hP hlaw τ hτ hτa => (H P g hP hlaw).2 τ hτ hτa⟩

end IGBlueprint.PrintedIV

