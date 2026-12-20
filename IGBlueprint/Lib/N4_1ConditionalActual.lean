import IGBlueprint.Lib.N4_1ConditionalRecord
import IGBlueprint.Lib.N4_1ConditionalCovRead
import IGBlueprint.Lib.N4_1ConditionalSumRead

/-! The actual launch experiment's conditional Gaussian field law is
obtained from its directed stopped prefix and original capacity record.
The only record inputs are the tested Poisson coefficients and stopped
Brownian innovation values of the genuine coupling. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {N : Nest} {A : Launch}

/-- The complete conditional Gaussian characters of the actual launch
experiment, given the genuine stopped prefix and its readable original
innovation and Poisson coefficients. In particular the mean and covariance
are obtained as measurable functions of the curve itself. -/
theorem launch_conditional_of_recorded_coefficients_read (hq : 0 < q)
    (hN : N.valid) (hA : A.valid N) [IsProbabilityMeasure P]
    (hC : SignedCoupling q A.word P F X B h)
    (r : RecordedDrive A.word X) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (driveInfo P A.word X r) τ)
    (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) :
    ∃ push : Test N.middle.inside →ₗ[ℝ] HTest,
      (∀ φ, tsupport (push φ : ℂ → ℝ) ⊆ localCoord A.embed '' points N.middle.inside) ∧
      (∀ u φ, against u (push φ) = against (u ∘ localCoord A.embed) φ) ∧
      (∀ T φ, A.localField N q T φ = T (push φ) + against (fun z => -chi q * A.arg z) φ) ∧
      ∀ (Z : Ω → Curve), Measurable[hτ.measurableSpace] Z →
        ∀ (hLaw : P.map (fun ω => (Z ω,A.localField N q (h ω))) = A.experiment N q),
        ∀ (T : Curve → ℝ≥0), Measurable T → (∀ᵐ ω ∂P, (T (Z ω):ℝ) = (τ ω).toReal) →
        ∀ (a : CoordJ → Curve → ℝ → ℝ), (∀ j, Measurable (fun p : Curve × ℝ => a j p.1 p.2)) →
          (∀ j, ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (Ioc 0 (τ ω).toReal)),
            a j (Z ω) u = against (chordPoisson (X ω).toDrive u.toNNReal) (push (comb N.middle.inside j))) →
        ∀ (b : Curve → ℝ≥0 → ℝ), (∀ t, Measurable (fun c => b c t)) →
          (∀ t : ℝ≥0, ∀ᵐ ω ∂P, b (Z ω) t = B (min (τ ω) (t : ℝ≥0∞)).toNNReal ω) →
        letI : IsFiniteMeasure (A.experiment N q) := by rw [← hLaw]; infer_instance
        ∃ (M₀ : Curve → Fld N.middle.inside) (C : Curve → CoordJ → CoordJ → ℝ),
          Measurable M₀ ∧ (∀ i j, Measurable fun c => C c i j) ∧
          (∀ φ : Test N.middle.inside, TendstoInMeasure P
            (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) (push φ)) B τ) atTop
            (fun ω => against (A.word.mean q) (push φ) + against (fun z => -chi q * A.arg z) φ - M₀ (Z ω) φ)) ∧
          (∀ i j, ∀ᵐ ω ∂P, C (Z ω) i j = greenCov (H \ (H ∩ (X ω).track (τ ω).toNNReal))
            (push (comb N.middle.inside i)) (push (comb N.middle.inside j))) ∧
          ∀ᵐ c ∂(A.experiment N q).fst, ∀ (J : Finset CoordJ) (v : J → ℝ),
            (∫ T', cexp (I * ((∑ j : J, v j * T' (comb N.middle.inside j) : ℝ) : ℂ))
              ∂(A.experiment N q).condKernel c) =
              charGaussian (∑ j : J, v j * M₀ c (comb N.middle.inside j))
                (∑ i : J, ∑ j : J, v i * v j * C c i j) := by
  obtain ⟨M,push,hM,hMart,hp,hchange,hlocal,hχ⟩ := launch_conditional_linear_at hq hN hA hC r hτ hτζ
  refine ⟨push,hp,hchange,hlocal,?_⟩
  intro Z hZ hLaw T hT hTread a ha haread b hb hbread
  letI : IsFiniteMeasure (A.experiment N q) := by rw [← hLaw]; infer_instance
  obtain ⟨M₀,hM₀,hMread⟩ := exists_launch_mean_reader hMart push hlocal (Z := Z)
    (fun j n => exists_predictable_sum_reader (push (comb N.middle.inside j)) (ha j) (haread j)
      (hτζ.mono fun _ hp => ne_top_of_lt hp) hb hbread n)
  obtain ⟨C,hCm,hCread⟩ := exists_launch_cov_reader hC hτζ hMart push hT hTread ha haread
  refine ⟨M₀,C,hM₀,hCm,fun φ => ?_,fun i j => ?_,launch_kernel_gaussian_record hq hN hA hC r hτ hτζ hZ hLaw
    hχ hM₀ hMread hCm hCread⟩
  · refine (hMart.1 (push φ)).congr_right ?_
    filter_upwards [hMread] with ω hω
    change A.localField N q (M ω) = M₀ (Z ω) at hω
    rw [← hω,hlocal]
    ring
  · exact (hCread i j).symm.trans (N2_2Integrand.vcov_eq_greenCov hC hτζ _ _)

/-- The original record-character interface follows from the stronger tested mean reading. -/
theorem launch_conditional_of_recorded_coefficients (hq : 0 < q)
    (hN : N.valid) (hA : A.valid N) [IsProbabilityMeasure P]
    (hC : SignedCoupling q A.word P F X B h)
    (r : RecordedDrive A.word X) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (driveInfo P A.word X r) τ)
    (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) :
    ∃ push : Test N.middle.inside →ₗ[ℝ] HTest,
      (∀ φ, tsupport (push φ : ℂ → ℝ) ⊆ localCoord A.embed '' points N.middle.inside) ∧
      (∀ u φ, against u (push φ) = against (u ∘ localCoord A.embed) φ) ∧
      (∀ T φ, A.localField N q T φ = T (push φ) + against (fun z => -chi q * A.arg z) φ) ∧
      ∀ (Z : Ω → Curve), Measurable[hτ.measurableSpace] Z →
        ∀ (hLaw : P.map (fun ω => (Z ω,A.localField N q (h ω))) = A.experiment N q),
        ∀ (T : Curve → ℝ≥0), Measurable T → (∀ᵐ ω ∂P, (T (Z ω):ℝ) = (τ ω).toReal) →
        ∀ (a : CoordJ → Curve → ℝ → ℝ), (∀ j, Measurable (fun p : Curve × ℝ => a j p.1 p.2)) →
          (∀ j, ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (Ioc 0 (τ ω).toReal)),
            a j (Z ω) u = against (chordPoisson (X ω).toDrive u.toNNReal) (push (comb N.middle.inside j))) →
        ∀ (b : Curve → ℝ≥0 → ℝ), (∀ t, Measurable (fun c => b c t)) →
          (∀ t : ℝ≥0, ∀ᵐ ω ∂P, b (Z ω) t = B (min (τ ω) (t : ℝ≥0∞)).toNNReal ω) →
        letI : IsFiniteMeasure (A.experiment N q) := by rw [← hLaw]; infer_instance
        ∃ (M₀ : Curve → Fld N.middle.inside) (C : Curve → CoordJ → CoordJ → ℝ),
          Measurable M₀ ∧ (∀ i j, Measurable fun c => C c i j) ∧
          (∀ i j, ∀ᵐ ω ∂P, C (Z ω) i j = greenCov (H \ (H ∩ (X ω).track (τ ω).toNNReal))
            (push (comb N.middle.inside i)) (push (comb N.middle.inside j))) ∧
          ∀ᵐ c ∂(A.experiment N q).fst, ∀ (J : Finset CoordJ) (v : J → ℝ),
            (∫ T', cexp (I * ((∑ j : J, v j * T' (comb N.middle.inside j) : ℝ) : ℂ))
              ∂(A.experiment N q).condKernel c) =
              charGaussian (∑ j : J, v j * M₀ c (comb N.middle.inside j))
                (∑ i : J, ∑ j : J, v i * v j * C c i j) := by
  obtain ⟨push,hp,hchange,hlocal,hrest⟩ :=
    launch_conditional_of_recorded_coefficients_read hq hN hA hC r hτ hτζ
  refine ⟨push,hp,hchange,hlocal,?_⟩
  intro Z hZ hLaw T hT hTread a ha haread b hb hbread
  obtain ⟨M,C,hM,hC,-,hCov,hchar⟩ := hrest Z hZ hLaw T hT hTread a ha haread b hb hbread
  exact ⟨M,C,hM,hC,hCov,hchar⟩

end IGBlueprint.Lib.N4_1
