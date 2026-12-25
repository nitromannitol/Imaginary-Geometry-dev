import IGBlueprint.Lib.PrintedP5Law
import IGBlueprint.Lib.PrintedP5PlaneGraph

/-!
# IG IV, Theorem 1.7: the whole plane with the field known modulo `2πχ`

The first two clauses of `PlaneModPLawStmt`, for all versions of the lines; `offGraph_planeP` gives
versions. In the first, for one line, the field given the stopped line is one Gaussian free field.
In the second, for a stopped line given the whole of a second line, it is a mixture over the multiple
of `2πχ` of the first line relative to the second. The third clause (one Gaussian once the lines have
met) is not proved here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

open PrintedP5

/-- One flow line in the plane, the field known modulo `2πχ`. -/
theorem printed_flowLine_planeModP (p : Seed) (u : ℂ) (v : ℝ) (hp : p.good) (hk : p.q < 4) :
    let b := Background.plane (period p.q)
    ∀ F : Fld b.U → OffRay, OffGraph b p u v F →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → Fld b.U),
      IsProbabilityMeasure P → HasLawOn P g b.law →
      let a := fun x => F (g x)
      ∀ τ : Ω → ℝ, RecordStop P (fun x => offPast (a x)) τ →
        (∀ᵐ x ∂P, 0 < τ x ∧ ∃ t : ℝ, 0 ≤ t ∧ (a x).size t = τ x) →
        let H := fun x => offStopped (a x) (τ x)
        AEMeasurable H P ∧
        ∃ M : Curve → Fld b.U, Measurable M ∧
          (∀ᵐ x ∂P, offOuter b.U b.m (offSet (H x)) (M (H x)) ∧
            offLine p (a x) (Icc 0 (offTime (a x) (τ x))) v 0 (offSet (H x)) (M (H x))) ∧
          ∀ φ : Test b.U, resonant (period p.q) φ →
            condExp (readSigma P H) P (fun x => cis (g x φ)) =ᵐ[P]
              fun x => charGaussian (M (H x) φ)
                (greenCov (points b.U \ offSet (H x)) φ φ) :=
  planeP_one_of_core p u v
    (PrintedP5.stopCore (b := Background.plane (period p.q)) (Or.inr rfl) hp hk trivial trivial v)

/-- A stopped line given the whole of a second line, the field known modulo `2πχ`. -/
theorem printed_flowLines_planeModP_mixture (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ)
    (hp : p.good) (hk : p.q < 4) :
    let b := Background.plane (period p.q)
    ∀ F₁ F₂ : Fld b.U → OffRay, OffGraph b p u₁ v₁ F₁ → OffGraph b p u₂ v₂ F₂ →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → Fld b.U),
      IsProbabilityMeasure P → HasLawOn P g b.law →
      let a₁ := fun x => F₁ (g x)
      let a₂ := fun x => F₂ (g x)
      ∀ τ : Ω → ℝ, RecordStop P (fun x s => ((a₂ x).sample, offPast (a₁ x) s)) τ →
        (∀ᵐ x ∂P, ∃ t : ℝ, 0 ≤ t ∧ (a₁ x).size t = τ x) →
        let H := fun x => ((a₂ x).sample, offStopped (a₁ x) (τ x))
        let K := fun D : (ℚ → Option Curve) × Curve => offWhole D.1 ∪ offHit D.2
        AEMeasurable H P ∧
        ∃ (ν : (ℚ → Option Curve) × Curve → Measure ℤ)
          (M : ((ℚ → Option Curve) × Curve) × ℤ → Fld b.U),
          Measurable ν ∧ Measurable M ∧
          (∀ᵐ x ∂P, IsProbabilityMeasure (ν (H x))) ∧
          (∀ᵐ x ∂P, ∀ᵐ k ∂ν (H x),
            offOuter b.U b.m (K (H x)) (M (H x, k)) ∧
            offLine p (a₁ x) (Icc 0 (offTime (a₁ x) (τ x))) v₁ (k * period p.q)
              (K (H x)) (M (H x, k)) ∧
            offLine p (a₂ x) (Ici 0) v₂ 0 (K (H x)) (M (H x, k))) ∧
          ∀ φ : Test b.U, resonant (period p.q) φ →
            condExp (readSigma P H) P (fun x => cis (g x φ)) =ᵐ[P]
              fun x => ∫ k, charGaussian (M (H x, k) φ)
                (greenCov (points b.U \ K (H x)) φ φ) ∂ν (H x) :=
  planeP_two_of_core p u₁ u₂ v₁ v₂
    (PrintedP5.pairCore (b := Background.plane (period p.q)) (Or.inr rfl) hp hk trivial trivial
      trivial v₁ v₂)

end IGBlueprint
