import IGBlueprint.Lib.N33_2_TailGaussian
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N30_2AmbientCov

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 15: the conditional mean of the field given the tail sigma field is a
distribution-valued random variable. -/

namespace IGBlueprint.Lib.N33_2

open LQGMetric

/-- A regular conditional law of the field given a sub-sigma-field of the sample space. -/
theorem exists_fieldKernel {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {U : Window} {h : Ω → Fld U} (hh : Measurable h)
    (B : MeasurableSpace Ω) (hb : B ≤ mΩ) :
    ∃ K : @Kernel Ω (Fld U) B _, @IsMarkovKernel Ω (Fld U) B _ K ∧
      ∀ f : Fld U → ℂ, StronglyMeasurable f → Integrable (fun x => f (h x)) P →
        P[fun x => f (h x) | B] =ᵐ[P] fun x => ∫ g, f g ∂(K x) := by
  haveI : Nonempty (Fld U) := ⟨0⟩
  have hid : @Measurable Ω Ω mΩ B id := measurable_id'' hb
  refine ⟨@condDistrib Ω Ω (Fld U) _ _ _ mΩ B h id P _, inferInstance, fun f hf hfi => ?_⟩
  have := condExp_ae_eq_integral_condDistrib (mβ := B) (μ := P) (X := id) (Y := h) hid
    hh.aemeasurable hf hfi
  rw [MeasurableSpace.comap_id] at this
  exact this

theorem MeanReader {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (U : Window) (m : ℂ → ℝ) (h : Ω → Fld U) (G : MeasurableSpace Ω) (W : Ω → Window)
    (hG : G ≤ mΩ) (hw : ∀ᵐ x ∂P, W x ≤ U) (hr : letI := mΩ; Recorded P G W) (hu : Greenian U) (hh : letI := mΩ; GFF P h m)
    (B : MeasurableSpace Ω) (hg : G ≤ B) (hb : B ≤ mΩ) (hc : ∀ φ : Test U, condExp B P (fun x => cis (h x φ)) =ᵐ[P] fun x =>
      charGaussian (condExp B P (fun y => h y φ) x) (greenCov (points (W x)) φ φ)) :
    ∃ M : Ω → Fld U, Measurable[B] M ∧
      ∀ φ : Test U, (fun x => M x φ) =ᵐ[P] condExp B P (fun x => h x φ) := by
  letI : MeasurableSpace Ω := mΩ
  have hhm : Measurable h := hh.2.1
  obtain ⟨K, hK, hKe⟩ := exists_fieldKernel P hhm B hb
  set a : Test U → Ω → ℝ := fun ψ => condExp B P (fun x => h x ψ) with ha
  have hlaw : ∀ ψ : Test U, ∀ᵐ x ∂P,
      (K x).map (fun g : Fld U => g ψ) =
        gaussianReal (a ψ x) (greenCov (points (W x)) ψ ψ).toNNReal := by
    intro ψ
    have hsm : ∀ᵐ x ∂P, ∀ t : ℚ,
        ∫ g, cis ((t : ℝ) * g ψ) ∂(K x) =
          charGaussian ((t : ℝ) * a ψ x) ((t : ℝ) ^ 2 * greenCov (points (W x)) ψ ψ) := by
      rw [ae_all_iff]
      intro t
      set χ : Test U := (t : ℝ) • ψ with hχ
      have heval : ∀ g : Fld U, g χ = (t : ℝ) * g ψ := fun g => by
        rw [hχ, map_smul, smul_eq_mul]
      have hf : StronglyMeasurable fun g : Fld U => cis (g χ) :=
        (continuous_cis.measurable.comp (N25_2.measurable_eval χ)).stronglyMeasurable
      have hfi : Integrable (fun x => cis (h x χ)) P :=
        Integrable.of_bound (hf.measurable.comp hhm).aestronglyMeasurable 1
          (.of_forall fun x => (norm_cis _).le)
      have h1 := hKe _ hf hfi
      have h2 : a χ =ᵐ[P] fun x => (t : ℝ) * a ψ x := by
        have e : (fun x => h x χ) = (t : ℝ) • fun x => h x ψ := by
          funext x
          simp only [heval, Pi.smul_apply, smul_eq_mul]
        simp only [ha, e]
        filter_upwards [condExp_smul (μ := P) (t : ℝ) (fun x => h x ψ) B] with x hx
        simpa using hx
      filter_upwards [h1, hc χ, h2, hw] with x k1 k2 k3 k4
      have hcov : greenCov (points (W x)) χ χ = (t : ℝ) ^ 2 * greenCov (points (W x)) ψ ψ :=
        N30_2AmbientCov.ambient_cov_smul_self hu.2 k4 (t : ℝ) ψ
      have e : (fun g : Fld U => cis (g χ)) = fun g => cis ((t : ℝ) * g ψ) := by
        funext g
        rw [heval]
      rw [← e, ← k1, k2, hcov]
      change charGaussian (a χ x) _ = _
      rw [k3]
    filter_upwards [hsm, hw] with x hx hwx
    have hv : 0 ≤ greenCov (points (W x)) ψ ψ := (N30_2AmbientCov.ambient_cov_bounds hu.2 hwx ψ).1
    have hev : Measurable fun g : Fld U => g ψ := N25_2.measurable_eval ψ
    haveI : IsProbabilityMeasure (K x) := hK.isProbabilityMeasure x
    haveI : IsProbabilityMeasure ((K x).map (fun g : Fld U => g ψ)) :=
      (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFun ?_
    refine Continuous.ext_on Rat.denseRange_cast continuous_charFun continuous_charFun ?_
    rintro _ ⟨t, rfl⟩
    rw [charFun_apply_real, charFun_gaussianReal, integral_map hev.aemeasurable (by fun_prop),
      Real.coe_toNNReal _ hv]
    have e : (fun g : Fld U => Complex.exp (((t : ℝ) : ℂ) * ((g ψ : ℝ) : ℂ) * Complex.I)) =
        fun g => cis ((t : ℝ) * g ψ) := by
      funext g
      simp only [cis, Complex.ofReal_mul]
    rw [e, hx t]
    unfold charGaussian
    congr 1
    push_cast
    ring
  have hcomb : ∀ᵐ x ∂P, ∀ c : CoordJ,
      (K x).map (fun g : Fld U => g (comb U c)) =
        gaussianReal (a (comb U c) x)
          (greenCov (points (W x)) (comb U c) (comb U c)).toNNReal :=
    ae_all_iff.2 fun c => hlaw _
  letI : MeasurableSpace Ω := B
  haveI : IsMarkovKernel K := hK
  set M : Ω → Fld U := fun x => N21_2.kernelMean U K x with hM
  have hMm : Measurable[B] M := N21_2.measurable_kernelMean U K
  refine ⟨M, hMm, fun φ => ?_⟩
  obtain ⟨c, hcl⟩ := N21_2.exists_comb_tendsto_all φ
  have hD : ∀ᵐ x ∂P, ∀ n, ∃ b w,
      (K x).map (fun g : Fld U => g (comb U (c n) - φ)) = gaussianReal b w := by
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [hlaw (comb U (c n) - φ)] with x hx
    exact ⟨_, _, hx⟩
  filter_upwards [hcomb, hlaw φ, hD] with x h1 h2 h3
  exact N21_2.kernelMean_test (fun c => ⟨_, _, h1 c⟩) φ h2 c hcl h3

end IGBlueprint.Lib.N33_2
