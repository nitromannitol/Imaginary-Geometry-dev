import IGBlueprint.Lib.N4_1ConditionalKernel
import IGBlueprint.Lib.N4_1ConditionalCountable

/-! Simultaneous Gaussian characters for the disintegration of the actual
launch experiment, read from its stopped curve. Only countably many mean
and Green readings need to be factored through the curve. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {N : Nest} {A : Launch}

/-- The actual conditional field law has all finite real Gaussian
characters on one full-measure set of stopped curve records, once the
conditional mean and countable Green readings are read from that record. -/
theorem launch_kernel_gaussian_record_general (hq : 0 < q) (hN : N.valid) (hA : A.valid N)
    (hC : SignedCoupling q A.word P F X B h)
    {τ : Ω → ℝ≥0∞} {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    [IsProbabilityMeasure P] {Z : Ω → Curve} (hZ : Measurable[G] Z)
    (hLaw : letI := mΩ; P.map (fun ω => (Z ω, A.localField N q (h ω))) = A.experiment N q)
    {M : Ω → HField} {push : Test N.middle.inside →ₗ[ℝ] HTest}
    (hχ : letI := mΩ; ∀ φ : Test N.middle.inside,
      P[fun ω => cis (A.localField N q (h ω) φ) | G] =ᵐ[P]
        fun ω => charGaussian (A.localField N q (M ω) φ)
          (N2_2Integrand.vcov P X τ (push φ) (push φ) ω))
    {M₀ : Curve → Fld N.middle.inside} (hM₀ : Measurable M₀)
    (hMread : letI := mΩ; A.localField N q ∘ M =ᵐ[P] M₀ ∘ Z)
    {C : Curve → CoordJ → CoordJ → ℝ} (hCm : ∀ i j, Measurable (fun c => C c i j))
    (hCread : letI := mΩ; ∀ i j, N2_2Integrand.vcov P X τ (push (comb N.middle.inside i))
        (push (comb N.middle.inside j)) =ᵐ[P] fun ω => C (Z ω) i j) :
    letI := mΩ
    letI : IsFiniteMeasure (A.experiment N q) := by rw [← hLaw]; infer_instance
    ∀ᵐ c ∂(A.experiment N q).fst, ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb N.middle.inside j) : ℝ) : ℂ))
        ∂(A.experiment N q).condKernel c) =
          charGaussian (∑ j : J, v j * M₀ c (comb N.middle.inside j))
            (∑ i : J, ∑ j : J, v i * v j * C c i j) := by
  letI := mΩ
  letI : IsFiniteMeasure (A.experiment N q) := by rw [← hLaw]; infer_instance
  apply ae_finite_gaussian_characters (comb N.middle.inside) (fun c => (A.experiment N q).condKernel c)
    (fun _ => inferInstance) (fun c j => M₀ c (comb N.middle.inside j)) C
  intro J v
  let φ : Test N.middle.inside := ∑ j : J, (v j : ℝ) • comb N.middle.inside j
  let g : Curve → ℂ := fun c => charGaussian (∑ j : J, (v j : ℝ) * M₀ c (comb N.middle.inside j))
    (∑ i : J, ∑ j : J, (v i : ℝ) * (v j : ℝ) * C c i j)
  have hg : Measurable g := by
    unfold g charGaussian
    have h1 : Measurable (fun c => ∑ j : J, (v j : ℝ) * M₀ c (comb N.middle.inside j)) :=
      Finset.measurable_sum _ fun j _ => measurable_const.mul ((measurable_distOn_apply _).comp hM₀)
    have h2 : Measurable (fun c => ∑ i : J, ∑ j : J, (v i : ℝ) * (v j : ℝ) * C c i j) :=
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => measurable_const.mul (hCm i j)
    exact Complex.measurable_exp.comp ((measurable_const.mul (Complex.measurable_ofReal.comp h1)).sub
      ((Complex.measurable_ofReal.comp h2).div_const _))
  have hchar : P[fun ω => cis (A.localField N q (h ω) φ) | G] =ᵐ[P] g ∘ Z := by
    filter_upwards [hχ φ, hMread,
      ae_all_iff.2 fun i : J => ae_all_iff.2 fun j : J => hCread i j] with ω h1 h2 h4
    rw [h1]
    change A.localField N q (M ω) = M₀ (Z ω) at h2
    rw [h2]
    unfold g
    simp only [Function.comp_apply,φ,map_sum,map_smul,smul_eq_mul]
    rw [N2_2Integrand.vcov_sum_sum hC]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h4 i j]
  have hk := launch_kernel_character hq hN hA hG hZ hC.2.1.2.1 hLaw φ hg hchar
  filter_upwards [hk] with c hc
  simpa only [φ, g, cis, map_sum,map_smul,smul_eq_mul, mul_comm I] using hc

/-- The original announcing-stop interface with off-trace covariance. -/
theorem launch_kernel_gaussian_record (hq : 0 < q) (hN : N.valid) (hA : A.valid N)
    (hC : SignedCoupling q A.word P F X B h)
    (r : RecordedDrive A.word X) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (driveInfo P A.word X r) τ)
    (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life)
    [IsProbabilityMeasure P] {Z : Ω → Curve} (hZ : Measurable[hτ.measurableSpace] Z)
    (hLaw : P.map (fun ω => (Z ω, A.localField N q (h ω))) = A.experiment N q)
    {M : Ω → HField} {push : Test N.middle.inside →ₗ[ℝ] HTest}
    (hχ : ∀ φ : Test N.middle.inside,
      P[fun ω => cis (A.localField N q (h ω) φ) | hτ.measurableSpace] =ᵐ[P]
        fun ω => charGaussian (A.localField N q (M ω) φ)
          (greenCov (H \ (H ∩ (X ω).track (τ ω).toNNReal)) (push φ) (push φ)))
    {M₀ : Curve → Fld N.middle.inside} (hM₀ : Measurable M₀)
    (hMread : A.localField N q ∘ M =ᵐ[P] M₀ ∘ Z)
    {C : Curve → CoordJ → CoordJ → ℝ} (hCm : ∀ i j, Measurable (fun c => C c i j))
    (hCread : ∀ i j, N2_2Integrand.vcov P X τ (push (comb N.middle.inside i))
        (push (comb N.middle.inside j)) =ᵐ[P] fun ω => C (Z ω) i j) :
    letI : IsFiniteMeasure (A.experiment N q) := by rw [← hLaw]; infer_instance
    ∀ᵐ c ∂(A.experiment N q).fst, ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb N.middle.inside j) : ℝ) : ℂ))
        ∂(A.experiment N q).condKernel c) =
          charGaussian (∑ j : J, v j * M₀ c (comb N.middle.inside j))
            (∑ i : J, ∑ j : J, v i * v j * C c i j) := by
  apply launch_kernel_gaussian_record_general hq hN hA hC (N2_2Integrand.stop_le hτ) hZ hLaw ?_ hM₀ hMread hCm hCread
  intro φ
  filter_upwards [hχ φ,N2_2Integrand.vcov_eq_greenCov hC hτζ (push φ) (push φ)] with ω h1 h2
  rw [h1,h2]

end IGBlueprint.Lib.N4_1
