import IGBlueprint.Lib.PrintedP5A4Banks
import IGBlueprint.Lib.PrintedP5CloseA
import IGBlueprint.Lib.PrintedP5CloseB
import IGBlueprint.Lib.PrintedP5Cases
import IGBlueprint.Lib.PrintedP5PhaseStop
import IGBlueprint.Lib.PrintedP5PhasePair
import IGBlueprint.Lib.PrintedP5Member

/-!
# IG IV, Theorem 1.7, last part: the conditional law given flow lines of `h_{αβ}`

The two printed statements, for one line stopped at a stopping time and for two lines, with no
hypothesis besides those of the statements. Here the parts are put together:
* the values of the mean of a stopped ray at its banks (`seed_ray_banks`);
* from these the core for one line and for two lines (`offStopCore_of_banks`, `offPairCore_of_banks`),
  in a proper domain and in the plane with the field known modulo `2πχ`;
* the step to the whole plane, with the field known modulo `r = 2π(χ+α)` and a random phase
  (`offStop_plane`, `offPair_plane`).

The values on a line are stated arc by arc and the constant on a line is random, so the law given the
lines is a mixture over the constants.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

open PrintedP5

/-- The bank values of the stopped rays, in every background of the core. -/
theorem PrintedP5.rayBanks : PrintedP5CloseB.RayBanksStmt := by
  intro b p hb hp hk hG F hF φ w i q ρ N hL hz o C hf M hM
  exact seed_ray_banks hb hp ⟨hp.1, hk⟩ hG hF φ w i q ρ N hL hz o hf hM

/-- The core for one line. -/
theorem PrintedP5.stopCore : PrintedP5Cases.StopCoreStmt := by
  intro b p hb hp hk h0 u hu v
  exact offStopCore_of_banks hb hp hk (fun hG F hF => PrintedP5.rayBanks hb hp hk hG F hF) h0 hu v

/-- The core for two lines. -/
theorem PrintedP5.pairCore : PrintedP5Cases.PairCoreStmt := by
  intro b p hb hp hk h0 u₁ u₂ hu₁ hu₂ v₁ v₂
  exact PrintedP5CloseB.offPairCore_of_banks PrintedP5.rayBanks hb hp hk h0 hu₁ hu₂ v₁ v₂

/-- One flow line of `h_{αβ}` from `w = exp u ≠ 0`, stopped at a positive stopping time `τ` of the
line. -/
theorem printed_flowLine_stop (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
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
                  (greenCov (points b.U \ offSet (H x)) φ φ) ∂ν (H x) :=
  PrintedP5Cases.flowLine_stop_of_core PrintedP5.stopCore offStop_plane b p u v hp hk hb h₀ hu μ hμ

/-- `η₁` from `exp u₁` stopped at a stopping time `τ` of `η₁` given `η₂`, and all of `η₂` from
`exp u₂`. `ν` is the law of the pair of constants. -/
theorem printed_flowLines_pair (b : Background) (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ)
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
                  (greenCov (points b.U \ K (H x)) φ φ) ∂ν (H x) :=
  PrintedP5Cases.flowLines_pair_of_core PrintedP5.pairCore offPair_plane b p u₁ u₂ v₁ v₂ hp hk hb
    h₀ hu₁ hu₂ μ hμ

end IGBlueprint
