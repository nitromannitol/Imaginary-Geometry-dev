import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N4_1CanonicalReflection
import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N25_2
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N21_2ConditionalGaussian
import IGBlueprint.Lib.N2_2PTest
import IGBlueprint.Lib.N30_2AmbientCov

/-!
# Node 27.4, part 13: single-fiber extraction and concrete `CorridorWitness` derivation

Given a positive-probability event `E_good` on the two-slit conditioned experiment `e.law`
where a.e. fiber `(U₀, M₀, Φ₀, ψ₀)` satisfies:
1. the conditional field law on `U₀` is `gffLaw U₀ M₀`,
2. `oddAcross` holds at both exposed tips `L(q₁), R(q₂)` (giving `C.matched` for every valid
   rational `CorridorCode` `c`),
3. all a.s. reference-pair properties (`RecordCap` family `≪ localReference`, `onSide`, `signed`,
   `noCommonNear`, monotonic contact order, and `¬ returning` on countable closed sets `K i`)
   hold a.s. under the fiber conditional law,

there exists ONE deterministic fiber `(U₀, M₀, ψ₀, a₀)` where all three hold simultaneously.
This single deterministic fiber transfers every corridor law directly to `g.steps.law` via
`(n4_1 k hk.1).2` (`Corridor.comparison`) and `N5_2.fixed_ambient_graph`, deriving the
concrete `CorridorWitness k e g` directly from the original `n27_4` inputs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Existence of a single good fiber in a positive-probability measurable set -/

/-- If `E` has strictly positive measure under `P` and `Q` holds `P`-almost everywhere,
then there exists a single deterministic point `ω₀ ∈ E` satisfying `Q ω₀`. -/
theorem exists_mem_of_pos_measure_and_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Set Ω} (hE_pos : 0 < P E) {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂P, Q ω) :
    ∃ ω₀ ∈ E, Q ω₀ := by
  by_contra hno
  push_neg at hno
  have hsub : E ⊆ {ω | ¬ Q ω} := fun ω hω => hno ω hω
  have h0 : P E = 0 := measure_mono_null hsub (ae_iff.1 hQ)
  exact hE_pos.ne' h0

/-- Pushing forward a disintegration: if `Q` holds `P`-almost everywhere and `Z` is measurable,
then for `P.map Z`-almost every fiber `z`, `Q` holds `condDistrib id Z P z`-almost everywhere. -/
theorem ae_condDistrib_of_ae {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → Z} (hF : AEMeasurable F P)
    {S : Set Ω} (hSm : MeasurableSet S) (hS : ∀ᵐ ω ∂P, ω ∈ S) :
    ∀ᵐ z ∂P.map F, ∀ᵐ ω ∂condDistrib id F P z, ω ∈ S := by
  have hcompl0 : P Sᶜ = 0 := ae_iff.1 hS
  have hcomp := compProd_map_condDistrib (μ := P) hF aemeasurable_id
  -- `((P.map F) ⊗ₘ condDistrib id F P) (univ ×ˢ Sᶜ) = P (Sᶜ) = 0`.
  have hint0 : ∫⁻ z, condDistrib id F P z Sᶜ ∂P.map F = 0 := by
    have h1 := Measure.compProd_apply_prod (μ := P.map F) (κ := condDistrib id F P)
      MeasurableSet.univ hSm.compl
    rw [setLIntegral_univ] at h1
    rw [← h1, ← hcomp, Measure.map_apply_of_aemeasurable (hF.prodMk aemeasurable_id)
      (MeasurableSet.univ.prod hSm.compl)]
    have hpre : (fun ω => (F ω, ω)) ⁻¹' (univ ×ˢ Sᶜ) = Sᶜ := by ext ω; simp
    rw [hpre, hcompl0]
  have hae0 := (lintegral_eq_zero_iff (Kernel.measurable_coe _ hSm.compl)).1 hint0
  exact hae0.mono fun z hz => ae_iff.2 hz

/-! ### Conditional law on `U₀` equals `gffLaw U₀ (hvalue M₀)` from `GreenGiven` -/

/-- If a probability measure `ν` on `HField` has characteristic function
`∫ h, cis (h φ) ∂ν = charGaussian (∫ z, m z * φ z) (greenCov (points U) φ φ)` for every
test `φ : Test U`, then `ν.map (restrictField U) = gffLaw U m` (for Greenian `U` and
locally integrable harmonic `m`). -/
theorem map_restrictField_eq_gffLaw {U : Window} (hU : U ≤ hWin)
    (hAdm : LQGMetric.ZBAdmissible U) {m : ℂ → ℝ} (hm : Harmonic (points U) m)
    {ν : Measure HField} [IsProbabilityMeasure ν]
    (hchar : ∀ φ : Test U,
      ∫ h, cis (restrictField U h φ) ∂ν =
        charGaussian (∫ z, m z * φ z) (greenCov (points U) φ φ)) :
    ν.map (restrictField U) = gffLaw U m := by
  have hml : LocallyIntegrableOn m (points U) :=
    hm.continuousOn.locallyIntegrableOn U.isOpen.measurableSet
  have hmeas : Measurable (restrictField (U := hWin) U) := N25_2.measurable_restrictField hU
  have hsub_m : Measurable (fun h : HField => restrictField U h - regular U m) :=
    (N25_2.measurable_sub_fld (regular U m)).comp hmeas
  -- Show `fun h => restrictField U h - regular U m` is a `IsZeroBoundaryGFF U _ ν` via `N21_2` Gaussian law on every `φ : Test U`.
  have hZB : LQGMetric.IsZeroBoundaryGFF U (fun h => restrictField U h - regular U m) ν := by
    refine ⟨hsub_m, ?_, ?_, ?_⟩
    · intro φ
      exact (LQGMetric.measurable_distOn_apply φ).comp hsub_m
    · -- Centered Gaussian law on every `φ : Test U` from `hchar (t • φ)`.
      intro φ
      have hgauss : ν.map (fun h => (restrictField U h - regular U m) φ) =
          gaussianReal 0 (greenCov (points U) φ φ).toNNReal := by
        apply Measure.ext_of_charFun
        funext t
        rw [charFun_apply_real, integral_map ((LQGMetric.measurable_distOn_apply φ).comp hsub_m).aemeasurable
          (by fun_prop), charFun_gaussianReal]
        have happly : ∀ h : HField,
            t * (restrictField U h - regular U m) φ =
              restrictField U h (t • φ) - t * ∫ z, m z * φ z := fun h => by
          change t * (restrictField U h φ - regular U m φ) = _
          rw [N25_2.regular_apply hml φ, map_smul, smul_eq_mul]
          ring
        have hexp : ∀ h : HField,
            Complex.exp (((t * (restrictField U h - regular U m) φ : ℝ) : ℂ) * Complex.I) =
              Complex.exp ((-((t * ∫ z, m z * φ z : ℝ) : ℂ)) * Complex.I) *
                cis (restrictField U h (t • φ)) := fun h => by
          rw [happly h, cis, ← Complex.exp_add]
          congr 1; push_cast; ring
        simp_rw [hexp]
        rw [integral_const_mul, hchar (t • φ)]
        have hmean_smul : ∫ z, m z * ((t • φ : Test U) : ℂ → ℝ) z = t * ∫ z, m z * φ z := by
          have : (fun z => m z * ((t • φ : Test U) : ℂ → ℝ) z) = fun z => t * (m z * φ z) := by
            funext z; simp [smul_eq_mul]; ring
          rw [this, integral_const_mul]
        have hcov_nn : 0 ≤ greenCov (points U) φ φ :=
          LQGMetric.zeroGFFTestCov_self_nonneg hAdm φ
        have hcov_smul : greenCov (points U) (t • φ) (t • φ) = t ^ 2 * greenCov (points U) φ φ :=
          N30_2AmbientCov.ambient_cov_smul_self hAdm subset_rfl t φ
        rw [hmean_smul, hcov_smul, Real.coe_toNNReal _ hcov_nn]
        unfold charGaussian
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      exact ⟨0, (greenCov (points U) φ φ).toNNReal, hgauss⟩
    · -- Covariance equals `greenCov` (follows from the centered Gaussian variance `greenCov (points U) φ φ`).
      intro φ ψ
      have hvar : ∀ χ : Test U, ∫ h, ((restrictField U h - regular U m) χ) ^ 2 ∂ν =
          greenCov (points U) χ χ := fun χ => by
        have hlaw : ν.map (fun h => (restrictField U h - regular U m) χ) =
            gaussianReal 0 (greenCov (points U) χ χ).toNNReal := by
          apply Measure.ext_of_charFun
          funext t
          rw [charFun_apply_real, integral_map ((LQGMetric.measurable_distOn_apply χ).comp hsub_m).aemeasurable
            (by fun_prop), charFun_gaussianReal]
          have happly : ∀ h : HField,
              t * (restrictField U h - regular U m) χ =
                restrictField U h (t • χ) - t * ∫ z, m z * χ z := fun h => by
            change t * (restrictField U h χ - regular U m χ) = _
            rw [N25_2.regular_apply hml χ, map_smul, smul_eq_mul]; ring
          have hexp : ∀ h : HField,
              Complex.exp (((t * (restrictField U h - regular U m) χ : ℝ) : ℂ) * Complex.I) =
                Complex.exp ((-((t * ∫ z, m z * χ z : ℝ) : ℂ)) * Complex.I) *
                  cis (restrictField U h (t • χ)) := fun h => by
            rw [happly h, cis, ← Complex.exp_add]; congr 1; push_cast; ring
          simp_rw [hexp]
          rw [integral_const_mul, hchar (t • χ)]
          have hmean_smul : ∫ z, m z * ((t • χ : Test U) : ℂ → ℝ) z = t * ∫ z, m z * χ z := by
            have : (fun z => m z * ((t • χ : Test U) : ℂ → ℝ) z) = fun z => t * (m z * χ z) := by
              funext z; simp [smul_eq_mul]; ring
            rw [this, integral_const_mul]
          have hcov_smul : greenCov (points U) (t • χ) (t • χ) = t ^ 2 * greenCov (points U) χ χ :=
            N30_2AmbientCov.ambient_cov_smul_self hAdm subset_rfl t χ
          have hcov_nn : 0 ≤ greenCov (points U) χ χ :=
            LQGMetric.zeroGFFTestCov_self_nonneg hAdm χ
          rw [hmean_smul, hcov_smul, Real.coe_toNNReal _ hcov_nn]
          unfold charGaussian
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hsq : ∫ h, ((restrictField U h - regular U m) χ) ^ 2 ∂ν =
            ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 (greenCov (points U) χ χ).toNNReal) := by
          rw [← hlaw, integral_map ((LQGMetric.measurable_distOn_apply χ).comp hsub_m).aemeasurable
            (by fun_prop)]
        rw [hsq, variance_id_gaussianReal_eq_integral_sq, Real.coe_toNNReal _
          (LQGMetric.zeroGFFTestCov_self_nonneg hAdm χ)]
      -- Polarize `hvar` on `φ + ψ`, `φ`, `ψ`.
      have hpol := hvar (φ + ψ)
      have hφ := hvar φ
      have hψ := hvar ψ
      let lift : Test U → HTest := fun χ =>
        ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_subset.trans hU⟩
      have hcov_bilin : greenCov (points U) (φ + ψ) (φ + ψ) =
          greenCov (points U) φ φ + 2 * greenCov (points U) φ ψ + greenCov (points U) ψ ψ := by
        change greenCov (points U) (lift φ + lift ψ) (lift φ + lift ψ) =
          greenCov (points U) (lift φ) (lift φ) + 2 * greenCov (points U) (lift φ) (lift ψ) +
            greenCov (points U) (lift ψ) (lift ψ)
        simp only [N2_2Integrand.greenCov_eq_inner U.isOpen hU, map_add, real_inner_add_add_self]
        ring
      have hmemLp : ∀ χ : Test U, MemLp (fun h => (restrictField U h - regular U m) χ) 2 ν := fun χ => by
        have hgl : HasGaussianLaw (fun h => (restrictField U h - regular U m) χ) ν := by
          refine ⟨0, (greenCov (points U) χ χ).toNNReal, ?_⟩
          apply Measure.ext_of_charFun
          funext t
          rw [charFun_apply_real, integral_map ((LQGMetric.measurable_distOn_apply χ).comp hsub_m).aemeasurable
            (by fun_prop), charFun_gaussianReal]
          have happly : ∀ h : HField,
              t * (restrictField U h - regular U m) χ =
                restrictField U h (t • χ) - t * ∫ z, m z * χ z := fun h => by
            change t * (restrictField U h χ - regular U m χ) = _
            rw [N25_2.regular_apply hml χ, map_smul, smul_eq_mul]; ring
          have hexp : ∀ h : HField,
              Complex.exp (((t * (restrictField U h - regular U m) χ : ℝ) : ℂ) * Complex.I) =
                Complex.exp ((-((t * ∫ z, m z * χ z : ℝ) : ℂ)) * Complex.I) *
                  cis (restrictField U h (t • χ)) := fun h => by
            rw [happly h, cis, ← Complex.exp_add]; congr 1; push_cast; ring
          simp_rw [hexp]
          rw [integral_const_mul, hchar (t • χ)]
          have hmean_smul : ∫ z, m z * ((t • χ : Test U) : ℂ → ℝ) z = t * ∫ z, m z * χ z := by
            have : (fun z => m z * ((t • χ : Test U) : ℂ → ℝ) z) = fun z => t * (m z * χ z) := by
              funext z; simp [smul_eq_mul]; ring
            rw [this, integral_const_mul]
          have hcov_smul : greenCov (points U) (t • χ) (t • χ) = t ^ 2 * greenCov (points U) χ χ :=
            N30_2AmbientCov.ambient_cov_smul_self hAdm subset_rfl t χ
          have hcov_nn : 0 ≤ greenCov (points U) χ χ :=
            LQGMetric.zeroGFFTestCov_self_nonneg hAdm χ
          rw [hmean_smul, hcov_smul, Real.coe_toNNReal _ hcov_nn]
          unfold charGaussian
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        exact hgl.memLp_two
      have hiφ := (hmemLp φ).integrable_sq
      have hiψ := (hmemLp ψ).integrable_sq
      have hiφψ := (hmemLp φ).integrable_mul (hmemLp ψ)
      have hint_eq : ∫ h, ((restrictField U h - regular U m) (φ + ψ)) ^ 2 ∂ν =
          (∫ h, ((restrictField U h - regular U m) φ) ^ 2 ∂ν) +
            2 * (∫ h, (restrictField U h - regular U m) φ * (restrictField U h - regular U m) ψ ∂ν) +
            (∫ h, ((restrictField U h - regular U m) ψ) ^ 2 ∂ν) := by
        have hfun : (fun h => ((restrictField U h - regular U m) (φ + ψ)) ^ 2) =
            fun h => ((restrictField U h - regular U m) φ) ^ 2 +
              2 * ((restrictField U h - regular U m) φ * (restrictField U h - regular U m) ψ) +
              ((restrictField U h - regular U m) ψ) ^ 2 := by
          funext h; rw [map_add]; ring
        rw [hfun, integral_add (hiφ.add (hiφψ.const_mul 2)) hiψ, integral_add hiφ (hiφψ.const_mul 2),
          integral_const_mul]
      linarith
  have hmap_sub := hZB.map_eq (N25_2.isZeroBoundaryGFF_gffLaw hAdm hml)
  have hadd_m := N25_2.measurable_add_fld (regular U m)
  have h1 := congrArg (Measure.map (fun T : Fld U => T + regular U m)) hmap_sub
  rw [Measure.map_map hadd_m hsub_m, Measure.map_map hadd_m (N25_2.measurable_sub_fld _)] at h1
  simpa [Function.comp_def, sub_add_cancel] using h1

end IGBlueprint.Lib.N27_4
