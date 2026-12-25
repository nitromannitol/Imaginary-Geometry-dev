import IGBlueprint.Lib.PrintedP5Stop
import IGBlueprint.Lib.PrintedP5Pair

/-!
# IG IV, Theorem 1.7: the two cases of the last part

The printed theorem speaks of a proper domain, where the field is known as it is, and of the whole plane, where it is
known modulo `r = 2π(χ+α)` and the lines have a random phase. Here both cases are put together, for one line stopped
at any positive stopping time and for two lines. The statements of `flowLine_stop_of_core` and
`flowLines_pair_of_core` are those of the printed theorems, word for word, with two hypotheses in front:

* the core, `StopCoreStmt` or `PairCoreStmt`: a proper domain, or the plane with the field known modulo `2πχ` and
  fixed angles;
* the step from the core to the field known modulo `r` with a random phase, `StopPlaneStmt` or `PairPlaneStmt`.

`PrintedP5Law` supplies both and states the theorems without them. In a proper domain the phase is zero, so its independence of the field is not used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

namespace PrintedP5Cases

/-! ## The hypotheses -/

/-- The core for one line, in every background of the core. -/
def StopCoreStmt : Prop :=
  ∀ {b : Background} {p : Seed} (_ : offCoreFits b p) (_ : p.good) (_ : p.q < 4) (_ : 0 ∈ points b.U)
    {u : ℂ} (_ : Complex.exp u ∈ points b.U) (v : ℝ), OffStopCore b p u v

/-- The core for two lines, in every background of the core. -/
def PairCoreStmt : Prop :=
  ∀ {b : Background} {p : Seed} (_ : offCoreFits b p) (_ : p.good) (_ : p.q < 4) (_ : 0 ∈ points b.U)
    {u₁ u₂ : ℂ} (_ : Complex.exp u₁ ∈ points b.U) (_ : Complex.exp u₂ ∈ points b.U) (v₁ v₂ : ℝ),
    OffPairCore b p u₁ u₂ v₁ v₂

/-- The statement of `offStop_plane`: one line in the whole plane, from the core modulo `2πχ`. -/
def StopPlaneStmt : Prop :=
  ∀ (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (_ : p.good) (_ : p.q < 4) (_ : b.fits p) (_ : b.U = ⊤)
    (μ : Measure ℝ) (_ : HaarPhases (period p.q) p.r μ)
    (_ : OffStopCore (Background.plane (period p.q)) p u v),
    ∃ F : Fld b.U × ℝ → OffRay, Measurable F ∧
      (∀ v' : ℝ, OffGraph b p u v' (fun h => F (h, v'))) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (ζ : Ω → ℝ),
        IsProbabilityMeasure P → HasLawOn P h b.law → HasLawOn P ζ μ → IndepFun h ζ P →
        let a := fun x => F (h x, v + ζ x)
        ∀ τ : Ω → ℝ, RecordStop P (fun x => offPast (a x)) τ →
          (∀ᵐ x ∂P, 0 < τ x ∧ ∃ t : ℝ, 0 ≤ t ∧ (a x).size t = τ x) →
          let H := fun x => offStopped (a x) (τ x)
          AEMeasurable H P ∧
          ∃ (ν : Curve → Measure ℝ) (M : Curve × ℝ → Fld b.U),
            Measurable ν ∧ Measurable M ∧
            (∀ᵐ x ∂P, IsProbabilityMeasure (ν (H x)) ∧
              (b.U ≠ ⊤ → ∀ᵐ c ∂ν (H x), ∃ n : ℤ, c = n * period p.q) ∧
              (b.U = ⊤ → ∀ᵐ c ∂ν (H x), c ∈ offPhases p)) ∧
            (∀ᵐ x ∂P, ∀ᵐ c ∂ν (H x),
              offOuter b.U b.m (offSet (H x)) (M (H x, c)) ∧
              offLine p (a x) (Icc 0 (offTime (a x) (τ x))) v c (offSet (H x)) (M (H x, c))) ∧
            ∀ φ : Test b.U, (b.U = ⊤ → resonant p.r φ) →
              condExp (readSigma P H) P (fun x => cis (h x φ)) =ᵐ[P]
                fun x => ∫ c, charGaussian (M (H x, c) φ)
                  (greenCov (points b.U \ offSet (H x)) φ φ) ∂ν (H x)

/-- The statement of `offPair_plane`: two lines in the whole plane, from the core modulo `2πχ`. -/
def PairPlaneStmt : Prop :=
  ∀ (b : Background) (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ)
    (_ : p.good) (_ : p.q < 4) (_ : b.fits p) (_ : b.U = ⊤)
    (μ : Measure ℝ) (_ : HaarPhases (period p.q) p.r μ)
    (_ : OffPairCore (Background.plane (period p.q)) p u₁ u₂ v₁ v₂),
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

/-! ## The two theorems -/

set_option linter.unusedVariables false in
/-- One flow line of `h_{αβ}` from `w = exp u ≠ 0`, stopped at a positive stopping time `τ` of the line, from the core
and the step to the random phase. -/
theorem flowLine_stop_of_core (hc : StopCoreStmt) (hw : StopPlaneStmt)
    (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (h₀ : 0 ∈ points b.U) (hu : Complex.exp u ∈ points b.U)
    (μ : Measure ℝ)
    (hμ : (b.U = ⊤ → HaarPhases (period p.q) p.r μ) ∧ (b.U ≠ ⊤ → μ = Measure.dirac 0)) :
    let w := Complex.exp u
    ∃ F : Fld b.U × ℝ → OffRay, Measurable F ∧
      (∀ v' : ℝ, OffGraph b p u v' (fun h => F (h, v'))) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (ζ : Ω → ℝ),
        IsProbabilityMeasure P → HasLawOn P h b.law → HasLawOn P ζ μ → IndepFun h ζ P →
        let a := fun x => F (h x, v + ζ x)
        ∀ τ : Ω → ℝ, RecordStop P (fun x => offPast (a x)) τ →
          (∀ᵐ x ∂P, 0 < τ x ∧ ∃ t : ℝ, 0 ≤ t ∧ (a x).size t = τ x) →
          let H := fun x => offStopped (a x) (τ x)
          AEMeasurable H P ∧
          ∃ (ν : Curve → Measure ℝ) (M : Curve × ℝ → Fld b.U),
            Measurable ν ∧ Measurable M ∧
            (∀ᵐ x ∂P, IsProbabilityMeasure (ν (H x)) ∧
              (b.U ≠ ⊤ → ∀ᵐ c ∂ν (H x), ∃ n : ℤ, c = n * period p.q) ∧
              (b.U = ⊤ → ∀ᵐ c ∂ν (H x), c ∈ offPhases p)) ∧
            (∀ᵐ x ∂P, ∀ᵐ c ∂ν (H x),
              offOuter b.U b.m (offSet (H x)) (M (H x, c)) ∧
              offLine p (a x) (Icc 0 (offTime (a x) (τ x))) v c (offSet (H x)) (M (H x, c))) ∧
            ∀ φ : Test b.U, (b.U = ⊤ → resonant p.r φ) →
              condExp (readSigma P H) P (fun x => cis (h x φ)) =ᵐ[P]
                fun x => ∫ c, charGaussian (M (H x, c) φ)
                  (greenCov (points b.U \ offSet (H x)) φ φ) ∂ν (H x) := by
  intro w
  by_cases hU : b.U = ⊤
  · exact hw b p u v hp hk hb hU μ (hμ.1 hU) (hc (Or.inr rfl) hp hk trivial trivial v)
  · obtain rfl := hμ.2 hU
    obtain ⟨F, m, g, h⟩ := offStop_proper b p u v hp hk hb hu hU (hc (Or.inl ⟨hb, hU⟩) hp hk h₀ hu v)
    exact ⟨F, m, g, fun P h' ζ hP hh hζ _ => h P h' ζ hP hh hζ⟩

set_option linter.unusedVariables false in
/-- `η₁` from `exp u₁` stopped at a stopping time `τ` of `η₁` given `η₂`, and all of `η₂` from `exp u₂`, from the core
and the step to the random phase. -/
theorem flowLines_pair_of_core (hc : PairCoreStmt) (hw : PairPlaneStmt)
    (b : Background) (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (h₀ : 0 ∈ points b.U) (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    (μ : Measure ℝ)
    (hμ : (b.U = ⊤ → HaarPhases (period p.q) p.r μ) ∧ (b.U ≠ ⊤ → μ = Measure.dirac 0)) :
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
                  (greenCov (points b.U \ K (H x)) φ φ) ∂ν (H x) := by
  intro w₁ w₂
  by_cases hU : b.U = ⊤
  · exact hw b p u₁ u₂ v₁ v₂ hp hk hb hU μ (hμ.1 hU) (hc (Or.inr rfl) hp hk trivial trivial trivial v₁ v₂)
  · obtain rfl := hμ.2 hU
    obtain ⟨F₁, F₂, m₁, m₂, g₁, g₂, h⟩ := offPair_proper b p u₁ u₂ v₁ v₂ hp hk hb hu₁ hu₂ hU
      (hc (Or.inl ⟨hb, hU⟩) hp hk h₀ hu₁ hu₂ v₁ v₂)
    exact ⟨F₁, F₂, m₁, m₂, g₁, g₂, fun P h' ζ hP hh hζ _ => h P h' ζ hP hh hζ⟩

end PrintedP5Cases

end IGBlueprint.PrintedP5
