import IGBlueprint.Lib.PrintedP5LineDefs

/-!
# IG IV, Theorem 1.7, last part: the common core for general stopping times

`OffStopCore` (one line, any stopping time) and `OffPairCore` (one line stopped, another line whole)
are the conditional laws which the statements on lines of `h_{αβ}` share. This file states them and
derives the two clauses on the field modulo `P = 2πχ`. Nothing here proves the core itself.

**The backgrounds** (`offCoreFits`): a proper domain, or the whole plane with the field modulo `P`.
The whole plane with the field modulo `r = 2π(χ+α)`, `α ≠ 0`, and a fixed phase is left out on
purpose. There the line is read from the representative whose pin lies in `[0, r)`. Adding `r` to a
lift of the field does not change this line, but it changes the line which the lift has locally. So
given the line and the phase, the condition on the pin remains, and the law is not expected to be a
mixture of Gaussian fields with the flow line values. The statement for that field averages over the
phase, and it is to be derived from the field modulo `P`.

**The integers.** In a proper domain the line leaves an unknown multiple of `P`; `ν` is its law given
the line. In the plane modulo `P` there is none for one line, and one (the difference) for two lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- The backgrounds of the core. -/
def offCoreFits (b : Background) (p : Seed) : Prop :=
  (b.fits p ∧ b.U ≠ ⊤) ∨ b = Background.plane (period p.q)

/-- One line, stopped at any positive stopping time. -/
def OffStopCore (b : Background) (p : Seed) (u : ℂ) (v : ℝ) : Prop :=
  ∀ F : Fld b.U → OffRay, OffGraph b p u v F →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U),
    IsProbabilityMeasure P → HasLawOn P h b.law →
    let a := fun x => F (h x)
    ∀ τ : Ω → ℝ, RecordStop P (fun x => offPast (a x)) τ →
      (∀ᵐ x ∂P, 0 < τ x ∧ ∃ t : ℝ, 0 ≤ t ∧ (a x).size t = τ x) →
      let H := fun x => offStopped (a x) (τ x)
      AEMeasurable H P ∧
      ∃ (ν : Curve → Measure ℤ) (M : Curve × ℤ → Fld b.U),
        Measurable ν ∧ Measurable M ∧
        (∀ᵐ x ∂P, IsProbabilityMeasure (ν (H x)) ∧ (b.U = ⊤ → ν (H x) = Measure.dirac 0)) ∧
        (∀ᵐ x ∂P, ∀ᵐ k ∂ν (H x),
          offOuter b.U b.m (offSet (H x)) (M (H x, k)) ∧
          offLine p (a x) (Icc 0 (offTime (a x) (τ x))) v (k * period p.q)
            (offSet (H x)) (M (H x, k))) ∧
        ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) →
          condExp (readSigma P H) P (fun x => cis (h x φ)) =ᵐ[P]
            fun x => ∫ k, charGaussian (M (H x, k) φ)
              (greenCov (points b.U \ offSet (H x)) φ φ) ∂ν (H x)

/-- One line stopped at any stopping time given the other line, and all of the other line. -/
def OffPairCore (b : Background) (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ) : Prop :=
  ∀ F₁ F₂ : Fld b.U → OffRay, OffGraph b p u₁ v₁ F₁ → OffGraph b p u₂ v₂ F₂ →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U),
    IsProbabilityMeasure P → HasLawOn P h b.law →
    let a₁ := fun x => F₁ (h x)
    let a₂ := fun x => F₂ (h x)
    ∀ τ : Ω → ℝ, RecordStop P (fun x s => ((a₂ x).sample, offPast (a₁ x) s)) τ →
      (∀ᵐ x ∂P, ∃ t : ℝ, 0 ≤ t ∧ (a₁ x).size t = τ x) →
      let H := fun x => ((a₂ x).sample, offStopped (a₁ x) (τ x))
      let K := fun D : (ℚ → Option Curve) × Curve => offWhole D.1 ∪ offHit D.2
      AEMeasurable H P ∧
      ∃ (ν : (ℚ → Option Curve) × Curve → Measure (ℤ × ℤ))
        (M : ((ℚ → Option Curve) × Curve) × ℤ × ℤ → Fld b.U),
        Measurable ν ∧ Measurable M ∧
        (∀ᵐ x ∂P, IsProbabilityMeasure (ν (H x)) ∧
          (b.U = ⊤ → ∀ᵐ k ∂ν (H x), k.2 = 0)) ∧
        (∀ᵐ x ∂P, ∀ᵐ k ∂ν (H x),
          offOuter b.U b.m (K (H x)) (M (H x, k)) ∧
          offLine p (a₁ x) (Icc 0 (offTime (a₁ x) (τ x))) v₁ (k.1 * period p.q)
            (K (H x)) (M (H x, k)) ∧
          offLine p (a₂ x) (Ici 0) v₂ (k.2 * period p.q) (K (H x)) (M (H x, k))) ∧
        ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) →
          condExp (readSigma P H) P (fun x => cis (h x φ)) =ᵐ[P]
            fun x => ∫ k, charGaussian (M (H x, k) φ)
              (greenCov (points b.U \ K (H x)) φ φ) ∂ν (H x)

theorem at_zero {ν : Measure ℤ} (e : ν = Measure.dirac 0) {q : ℤ → Prop} (h : ∀ᵐ k ∂ν, q k) :
    q 0 := by
  subst e
  exact (ae_dirac_iff MeasurableSet.of_discrete).1 h

theorem integral_at_zero {ν : Measure ℤ} (e : ν = Measure.dirac 0) (f : ℤ → ℂ) :
    ∫ k, f k ∂ν = f 0 := by
  subst e
  exact integral_dirac f 0

/-- The core for one line gives the first clause for the field modulo `2πχ`. -/
theorem planeP_one_of_core (p : Seed) (u : ℂ) (v : ℝ)
    (hc : OffStopCore (Background.plane (period p.q)) p u v) :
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
                (greenCov (points b.U \ offSet (H x)) φ φ) := by
  intro b F hF Ω _ P g hP hg a τ hτ hpos H
  obtain ⟨hH, ν, M, -, hM, hν, hval, hlaw⟩ := hc F hF P g hP hg τ hτ hpos
  refine ⟨hH, fun D => M (D, 0), hM.comp (measurable_id.prodMk measurable_const), ?_, ?_⟩
  · filter_upwards [hν, hval] with x h1 h2
    have h4 := at_zero (h1.2 rfl) h2
    simpa only [Int.cast_zero, zero_mul] using h4
  · intro φ hφ
    refine (hlaw φ fun _ => hφ).trans ?_
    filter_upwards [hν] with x h1
    exact integral_at_zero (h1.2 rfl) _

/-- The core for two lines gives the second clause for the field modulo `2πχ`. -/
theorem planeP_two_of_core (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ)
    (hc : OffPairCore (Background.plane (period p.q)) p u₁ u₂ v₁ v₂) :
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
                (greenCov (points b.U \ K (H x)) φ φ) ∂ν (H x) := by
  intro b F₁ F₂ hF₁ hF₂ Ω _ P g hP hg a₁ a₂ τ hτ hpos H K
  obtain ⟨hH, ν, M, hνm, hM, hν, hval, hlaw⟩ := hc F₁ F₂ hF₁ hF₂ P g hP hg τ hτ hpos
  have hfst : Measurable (Prod.fst : ℤ × ℤ → ℤ) := measurable_fst
  refine ⟨hH, fun D => (ν D).map Prod.fst, fun y => M (y.1, (y.2, 0)),
    (Measure.measurable_map _ hfst).comp hνm,
    hM.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)), ?_, ?_, ?_⟩
  · filter_upwards [hν] with x h1
    have := h1.1
    exact (Measure.isProbabilityMeasure_map_iff hfst.aemeasurable).2 inferInstance
  · filter_upwards [hν, hval] with x h1 h2
    refine (ae_map_iff hfst.aemeasurable MeasurableSet.of_discrete).2 ?_
    filter_upwards [h1.2 rfl, h2] with k h3 h4
    obtain ⟨i, j⟩ := k
    obtain rfl : j = 0 := h3
    simpa only [Int.cast_zero, zero_mul] using h4
  · intro φ hφ
    refine (hlaw φ fun _ => hφ).trans ?_
    filter_upwards [hν] with x h1
    show ∫ k, _ ∂ν (H x) = ∫ k, _ ∂(ν (H x)).map Prod.fst
    rw [integral_map hfst.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [h1.2 rfl] with k h3
    obtain ⟨i, j⟩ := k
    obtain rfl : j = 0 := h3
    rfl

end IGBlueprint.PrintedP5
