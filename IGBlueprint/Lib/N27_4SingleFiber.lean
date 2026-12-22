import IGBlueprint.S27OrderData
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
    rw [← h1, hcomp, Measure.map_apply_of_aemeasurable (hF.prodMk aemeasurable_id)
      (MeasurableSet.univ.prod hSm.compl)]
    have hpre : (fun ω => (F ω, id ω)) ⁻¹' (univ ×ˢ Sᶜ) = Sᶜ := by ext ω; simp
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
  have hgl : ∀ χ : Test U,
      ν.map (fun h => (restrictField U h - regular U m) χ) =
        gaussianReal 0 (greenCov (points U) χ χ).toNNReal := fun χ => by
    apply Measure.ext_of_charFun
    funext t
    have hmp : Measurable (fun h : HField => (restrictField U h - regular U m) χ) :=
      (LQGMetric.measurable_distOn_apply χ).comp hsub_m
    rw [charFun_apply_real]
    have himg : ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
        ∂(ν.map (fun h => (restrictField U h - regular U m) χ)) =
        ∫ h, Complex.exp (((t * (restrictField U h - regular U m) χ : ℝ) : ℂ) * Complex.I) ∂ν := by
      rw [integral_map hmp.aemeasurable (by fun_prop : Continuous fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
      congr 1; funext h; push_cast; rfl
    rw [himg, charFun_gaussianReal]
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
    have hcov_nn : 0 ≤ greenCov (points U) χ χ :=
      LQGMetric.zeroGFFTestCov_self_nonneg hAdm χ
    have hcov_smul : greenCov (points U) ⇑(t • χ) ⇑(t • χ) = t ^ 2 * greenCov (points U) ⇑χ ⇑χ := by
      have h1 := N30_2AmbientCov.ambient_cov_smul_self hAdm subset_rfl t χ
      exact h1
    rw [hmean_smul, hcov_smul, Real.coe_toNNReal _ hcov_nn]
    unfold charGaussian
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hmean0 : ∀ χ : Test U, ∫ h, (restrictField U h - regular U m) χ ∂ν = 0 := fun χ => by
    have hm_χ : Measurable (fun h : HField => (restrictField U h - regular U m) χ) :=
      (LQGMetric.measurable_distOn_apply χ).comp hsub_m
    have h1 : ∫ h, (restrictField U h - regular U m) χ ∂ν =
        ∫ x : ℝ, x ∂(ν.map (fun h => (restrictField U h - regular U m) χ)) :=
      (integral_map hm_χ.aemeasurable continuous_id.aestronglyMeasurable).symm
    rw [h1, hgl χ, integral_id_gaussianReal]
  have hZB : LQGMetric.IsZeroBoundaryGFF U (fun h => restrictField U h - regular U m) ν := by
    refine ⟨hsub_m, ?_, ?_, hmean0, ?_⟩
    · intro φ
      exact (LQGMetric.measurable_distOn_apply φ).comp hsub_m
    · refine ⟨fun I => ?_⟩
      let X_I : HField → I → ℝ := fun h φ => (restrictField U h - regular U m) φ.1
      have hI_m : Measurable X_I :=
        measurable_pi_iff.2 fun φ => (LQGMetric.measurable_distOn_apply φ.1).comp hsub_m
      have hgauss : IsGaussian (ν.map X_I) := by
        refine ⟨fun L => ?_⟩
        let χ : Test U := ∑ i : I, L (Pi.single i 1) • i.1
        have hcomp : (fun h : HField => L (X_I h)) =
            fun h : HField => (restrictField U h - regular U m) χ := by
          funext h
          have hvec : X_I h =
              ∑ i : I, (restrictField U h - regular U m) i.1 • Pi.single i (1 : ℝ) := by
            ext j; simp [X_I, Finset.sum_apply, Pi.single_apply]
          rw [hvec, map_sum]
          simp [χ, map_sum, map_smul, smul_eq_mul, mul_comm]
        rw [Measure.map_map L.continuous.measurable hI_m]
        have hlaw_χ : ν.map (⇑L ∘ X_I) = gaussianReal 0 (greenCov (points U) χ χ).toNNReal := by
          change ν.map (fun h : HField => L (X_I h)) = _
          rw [hcomp, hgl χ]
        have hμ_eq : ∫ (x : I → ℝ), L x ∂(ν.map X_I) = 0 := by
          rw [integral_map hI_m.aemeasurable L.continuous.aestronglyMeasurable]
          have h1 := integral_map (L.continuous.measurable.comp hI_m).aemeasurable
            (continuous_id.aestronglyMeasurable (μ := ν.map (⇑L ∘ X_I)))
          change ∫ h, (⇑L ∘ X_I) h ∂ν = 0
          rw [show (∫ h, (⇑L ∘ X_I) h ∂ν) = ∫ x, id x ∂(ν.map (⇑L ∘ X_I)) from by simpa using h1.symm,
            hlaw_χ]
          exact integral_id_gaussianReal
        have hv_eq : Var[⇑L; ν.map X_I] = (greenCov (points U) χ χ).toNNReal := by
          rw [variance_map L.continuous.aemeasurable hI_m.aemeasurable]
          have hv1 := variance_id_gaussianReal (μ := 0) (v := (greenCov (points U) χ χ).toNNReal)
          rw [← hlaw_χ, variance_map aemeasurable_id (L.continuous.measurable.comp hI_m).aemeasurable] at hv1
          exact hv1
        rw [hμ_eq, hv_eq, Real.toNNReal_coe]
        exact hlaw_χ
      exact { isGaussian_map := hgauss, aemeasurable := hI_m.aemeasurable }
    · -- Covariance equals `greenCov` (follows from the centered Gaussian variance `greenCov (points U) φ φ`).
      intro φ ψ
      have hvar : ∀ χ : Test U, ∫ h, ((restrictField U h - regular U m) χ) ^ 2 ∂ν =
          greenCov (points U) χ χ := fun χ => by
        have hm_χ : Measurable (fun h : HField => (restrictField U h - regular U m) χ) :=
          (LQGMetric.measurable_distOn_apply χ).comp hsub_m
        have hsq : ∫ h, ((restrictField U h - regular U m) χ) ^ 2 ∂ν =
            ∫ x : ℝ, x ^ 2 ∂(ν.map (fun h => (restrictField U h - regular U m) χ)) :=
          (integral_map hm_χ.aemeasurable
            (continuous_pow 2).aestronglyMeasurable).symm
        have hvid : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 (greenCov (points U) χ χ).toNNReal) =
            (greenCov (points U) χ χ).toNNReal := by
          have hv := variance_id_gaussianReal (μ := 0) (v := (greenCov (points U) χ χ).toNNReal)
          rw [variance_eq_integral aemeasurable_id] at hv
          simp only [id_eq, integral_id_gaussianReal, sub_zero] at hv
          exact hv
        rw [hsq, hgl χ, hvid]
        exact Real.coe_toNNReal _ (LQGMetric.zeroGFFTestCov_self_nonneg hAdm χ)
      have hpol := hvar (φ + ψ)
      have hφ := hvar φ
      have hψ := hvar ψ
      let lift : Test U → HTest := fun χ =>
        ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_subset.trans hU⟩
      have hcov_bilin : greenCov (points U) (φ + ψ) (φ + ψ) =
          greenCov (points U) φ φ + 2 * greenCov (points U) φ ψ + greenCov (points U) ψ ψ := by
        have hG : ∀ (f g : HTest), greenCov (points U) f g =
            @inner ℝ _ _ (N2_2Integrand.covL U.isOpen hU f) (N2_2Integrand.covL U.isOpen hU g) :=
          fun f g => N2_2Integrand.greenCov_eq_inner U.isOpen hU f g
        have hadd : lift (φ + ψ) = lift φ + lift ψ := rfl
        have h1 := hG (lift (φ + ψ)) (lift (φ + ψ))
        have h2 := hG (lift φ) (lift φ)
        have h3 := hG (lift φ) (lift ψ)
        have h4 := hG (lift ψ) (lift ψ)
        change greenCov (points U) (lift (φ + ψ)) (lift (φ + ψ)) =
          greenCov (points U) (lift φ) (lift φ) + 2 * greenCov (points U) (lift φ) (lift ψ) +
            greenCov (points U) (lift ψ) (lift ψ)
        rw [h1, h2, h3, h4, hadd]
        simp only [map_add, real_inner_add_add_self]
      have hmemLp : ∀ χ : Test U, MemLp (fun h => (restrictField U h - regular U m) χ) 2 ν := fun χ => by
        have hm_χ : Measurable (fun h : HField => (restrictField U h - regular U m) χ) :=
          (LQGMetric.measurable_distOn_apply χ).comp hsub_m
        have hgauss_id : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 (greenCov (points U) χ χ).toNNReal) :=
          memLp_id_gaussianReal 2
        rw [← hgl χ] at hgauss_id
        exact (memLp_map_measure_iff (p := 2) aestronglyMeasurable_id hm_χ.aemeasurable).1 hgauss_id
      have hiφ := (hmemLp φ).integrable_sq
      have hiψ := (hmemLp ψ).integrable_sq
      have hiφψ := (hmemLp φ).integrable_mul (hmemLp ψ)
      have hint_eq : ∫ h, ((restrictField U h - regular U m) (φ + ψ)) ^ 2 ∂ν =
          (∫ h, ((restrictField U h - regular U m) φ) ^ 2 ∂ν) +
            2 * (∫ h, (restrictField U h - regular U m) φ * (restrictField U h - regular U m) ψ ∂ν) +
            (∫ h, ((restrictField U h - regular U m) ψ) ^ 2 ∂ν) := by
        have hfun : ∀ h : HField, ((restrictField U h - regular U m) (φ + ψ)) ^ 2 =
            ((restrictField U h - regular U m) φ) ^ 2 +
              2 * ((restrictField U h - regular U m) φ * (restrictField U h - regular U m) ψ) +
              ((restrictField U h - regular U m) ψ) ^ 2 := fun h => by rw [map_add]; ring
        have hadd1 := integral_add (μ := ν)
          (f := fun h : HField => ((restrictField U h - regular U m) φ) ^ 2 +
            2 * ((restrictField U h - regular U m) φ * (restrictField U h - regular U m) ψ))
          (g := fun h : HField => ((restrictField U h - regular U m) ψ) ^ 2)
          (hiφ.add (hiφψ.const_mul 2)) hiψ
        have hadd2 := integral_add (μ := ν)
          (f := fun h : HField => ((restrictField U h - regular U m) φ) ^ 2)
          (g := fun h : HField => 2 * ((restrictField U h - regular U m) φ * (restrictField U h - regular U m) ψ))
          hiφ (hiφψ.const_mul 2)
        have hcm := integral_const_mul (μ := ν) (2 : ℝ)
          (fun h : HField => (restrictField U h - regular U m) φ * (restrictField U h - regular U m) ψ)
        simp_rw [hfun]
        rw [hadd1, hadd2, hcm]
      rw [ProbabilityTheory.covariance_eq_sub (hmemLp φ) (hmemLp ψ), hmean0 φ, hmean0 ψ, mul_zero, sub_zero]
      have hgoal : ∫ (x : HField),
          (restrictField U x - regular U m) φ * (restrictField U x - regular U m) ψ ∂ν =
          greenCov (points U) ⇑φ ⇑ψ := by
        have h1 : greenCov (points U) (lift (φ + ψ)) (lift (φ + ψ)) =
            greenCov (points U) (lift φ) (lift φ) + 2 * greenCov (points U) (lift φ) (lift ψ) +
              greenCov (points U) (lift ψ) (lift ψ) := hcov_bilin
        have hpol' : ∫ h, ((restrictField U h - regular U m) (φ + ψ)) ^ 2 ∂ν =
            greenCov (points U) (lift (φ + ψ)) (lift (φ + ψ)) := hpol
        have hφ' : ∫ h, ((restrictField U h - regular U m) φ) ^ 2 ∂ν =
            greenCov (points U) (lift φ) (lift φ) := hφ
        have hψ' : ∫ h, ((restrictField U h - regular U m) ψ) ^ 2 ∂ν =
            greenCov (points U) (lift ψ) (lift ψ) := hψ
        have hres : greenCov (points U) (lift φ) (lift ψ) = greenCov (points U) ⇑φ ⇑ψ := rfl
        linarith [hint_eq, hpol', hφ', hψ', h1, hres]
      exact hgoal
  have hmap_sub := hZB.map_eq (N25_2.isZeroBoundaryGFF_gffLaw hAdm hml)
  have hadd_m := N25_2.measurable_add_fld (regular U m)
  have h1 := congrArg (Measure.map (fun T : Fld U => T + regular U m)) hmap_sub
  rw [Measure.map_map hadd_m hsub_m, Measure.map_map hadd_m (N25_2.measurable_sub_fld _)] at h1
  simpa [Function.comp_def, sub_add_cancel] using h1

end IGBlueprint.Lib.N27_4
