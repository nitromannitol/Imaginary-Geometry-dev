import IGBlueprint.Lib.N4_1KernelLaw
import IGBlueprint.Lib.N4_1KernelAbs
import IGBlueprint.Lib.N2_3Couple

/-! # Node 4.1, the stop kernel

`StopKernel` (`N4_1PartsDefs`): for stages with a good evolution of an ordered word and a finite
stop `σ` up to the lifetime, there is a law `R` of the sample and a coupled field whose conditional
law at the stop is the Gaussian `Γ ω` with the Green form of the complement of the trace up to `σ`
and a mean `M ω` which is the limit of the predictable sums.

`R` is the law of the sample and the reference field of node 2.2, `Γ` is its conditional law over
the σ-algebra stopped at `σ`, and `M` is the conditional mean. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Kernel

open IGBlueprint IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Cut IGBlueprint.Lib.N4_1Hit
open IGBlueprint.Lib.N2_2Integrand (vcov filt refμ meanD refμ_map_fst meanD_apply)
open IGBlueprint.Lib.N4_1Diff (Ev)

theorem coupled_unique {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered) :
    ∀ μ, IsCoupledLaw q w μ → μ = coupled q w := by
  intro μ hμ
  obtain ⟨ν, -, hu⟩ := (N2_3.clause1 q hq w hw).1
  have h := Classical.epsilon_spec (p := IsCoupledLaw q w) ⟨μ, hμ⟩
  exact (hu μ hμ).trans (hu _ h).symm

theorem vcov_nonneg_ev {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ} (hE : Ev q w P F X β)
    (σ : Ω → ℝ≥0∞) (φ : HTest) (ω : Ω) : 0 ≤ vcov P X σ φ φ ω := by
  rw [N2_2Integrand.vcov_self_eq]
  exact sub_nonneg.2 (N4_1Diff.Qf_le hE σ φ ω)

/-- **The stop kernel of node 4.1.** -/
theorem main : IGBlueprint.Lib.N4_1Parts.StopKernel := by
  intro q w hq hw Ω mΩ P F X β σ hG hσ hσl
  have hσ' : IsStoppingTime (filt F P) fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞) := hσ
  have hP : IsProbabilityMeasure P := hG.evol.1
  have hE := ev_of_good hG
  have hreg : ∀ᵐ ω ∂P, (X ω).generated := hG.reg.mono fun _ h => h.2
  obtain ⟨μ, hμp, hμ, hC⟩ := exists_coupling hq hG
  have hle : hσ'.measurableSpace ≤ mΩ := N2_2Integrand.stop_le hσ'
  set ρ : Measure ((Ω × HField) × HField) := refμ hC with hρ
  have hρp : IsProbabilityMeasure ρ := by rw [hρ]; infer_instance
  have hρ1 : ρ.map Prod.fst = μ := refμ_map_fst hC
  set f : (Ω × HField) × HField → Ω := fun x => x.1.1 with hfdef
  have hf : Measurable f := measurable_fst.comp measurable_fst
  have hfP : ρ.map f = P := by
    rw [← hμ, ← hρ1, Measure.map_map measurable_fst measurable_fst]
    rfl
  have hlift : ∀ {p : Ω → Prop}, (∀ᵐ ω ∂P, p ω) → ∀ᵐ x ∂ρ, p (f x) := fun {p} h => by
    rw [← hfP] at h
    exact ae_of_ae_map hf.aemeasurable h
  -- the reference field is coupled with the stages
  have hS : SignedCoupling q w ρ (InteractingSLE.Coupling.filtrationFst
      (InteractingSLE.Coupling.filtrationFst F HField) HField) (fun x => X (f x))
      (fun t x => β t (f x)) fun x => x.2 :=
    ⟨hρp, N2_2Integrand.isOptionalHullCoupling_ref hC hq, hlift hE.2.2⟩
  have hXf : Measurable fun x => (X (f x), x.2) := (hG.meas.comp hf).prodMk measurable_snd
  have hlaw : ρ.map (fun x => (X (f x), x.2)) = coupled q w :=
    coupled_unique hq hw _ ⟨⟨_, inferInstance, ρ⟩, fun x => X (f x), fun x => x.2,
      ⟨hG.meas.comp hf, ⟨_, _, hS⟩, hlift hG.reg⟩, hXf.aemeasurable, rfl⟩
  -- versions of the limits known at the stop
  have hJex : ∀ φ : HTest, ∃ J : Ω → ℝ, Measurable[hσ'.measurableSpace] J ∧
      N4_1Diff.ilimF hE hσ' φ =ᵐ[P] J := fun φ => by
    obtain ⟨J, hJ, hJ'⟩ := aesm_ilimF_ev hE hσ' φ
    exact ⟨J, hJ.measurable, hJ'⟩
  choose J hJm hJI using hJex
  set V : HTest → Ω → ℝ := fun φ => vcov P X (fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) φ φ with hVdef
  have hVm : ∀ φ, Measurable[hσ'.measurableSpace] (V φ) := fun φ => measurable_vcov_ev hE hσ' φ φ
  have hV0 : ∀ φ ω, 0 ≤ V φ ω := fun φ ω => vcov_nonneg_ev hE _ φ ω
  have hker : ∀ φ A, MeasurableSet[hσ'.measurableSpace] A →
      ∫ x in f ⁻¹' A, cexp (I * ((x.2 φ : ℝ) : ℂ)) ∂ρ =
        ∫ x in f ⁻¹' A, charGaussian (meanD w q φ - J φ (f x)) (V φ (f x)) ∂ρ := fun φ A hA =>
    setIntegral_ref hE hσ' hμ hC hq hreg hσl ((hJm φ).mono hle le_rfl) (hJI φ) hA
  -- the conditional mean and the conditional law
  obtain ⟨M, -, hM⟩ := exists_mean_of_kernel (𝒜 := MeasurableSpace.comap f hσ'.measurableSpace)
    (m := hσ'.measurableSpace) (Y := fun x : (Ω × HField) × HField => x.2) (m₀ := meanD w q)
    (J := J) (V := V) rfl hf hfP measurable_snd (N2_2Integrand.gff_centred hS) hle hJm hVm hV0
    (fun t φ => ilimF_smul_ev hE hσ' hμ hC t ((hJm φ).mono hle le_rfl)
      ((hJm (t • φ)).mono hle le_rfl) (hJI φ) (hJI (t • φ)))
    (fun t φ ω => by
      simp only [hVdef]
      rw [N2_2Integrand.vcov_smul_left, N2_2Integrand.vcov_smul_right]
      ring) hker
  obtain ⟨Γ, hΓp, hΓc, hΓn⟩ := exists_disintegration (m := hσ'.measurableSpace) hf hfP
    (Y := fun x : (Ω × HField) × HField => x.2) measurable_snd hle
  have hpm : Measurable fun x : (Ω × HField) × HField => (f x, x.2) := hf.prodMk measurable_snd
  have hR1 : (ρ.map fun x => (f x, x.2)).map Prod.fst = P := by
    rw [Measure.map_map measurable_fst hpm]
    exact hfP
  refine ⟨ρ.map fun x => (f x, x.2), Γ, M, hR1, ?_, ?_, ?_, ?_⟩
  · -- the field is coupled with the stages
    have hXm : Measurable fun p : Ω × HField => (X p.1, p.2) :=
      (hG.meas.comp measurable_fst).prodMk measurable_snd
    exact (Measure.map_map hXm hpm).trans hlaw
  · -- the conditional law is Gaussian
    have hcomb : ∀ᵐ ω ∂P, ∀ c : LQGMetric.CoordJ,
        ∫ g : HField, cexp (I * ((g (LQGMetric.comb hWin c) : ℝ) : ℂ)) ∂(Γ ω) =
          charGaussian (meanD w q (LQGMetric.comb hWin c) - J (LQGMetric.comb hWin c) ω)
            (V (LQGMetric.comb hWin c) ω) := by
      refine ae_all_iff.2 fun c => ?_
      refine hΓc _ _ 1 (measurable_cexp_test _) ?_ (norm_cexp_test _)
        (fun ω => norm_charGaussian_le (hV0 _ ω)) (hker _)
      exact continuous_charGaussian.measurable.comp (((hJm _).const_sub _).prodMk (hVm _))
    have hMc : ∀ᵐ ω ∂P, ∀ c : LQGMetric.CoordJ, M ω (LQGMetric.comb hWin c) =
        meanD w q (LQGMetric.comb hWin c) - J (LQGMetric.comb hWin c) ω :=
      ae_all_iff.2 fun c => hM _
    filter_upwards [hcomb, hMc, vcov_eq_greenCov_of_le hE hq hreg hσl, hreg] with ω h1 h2 h3 h4
    have hη := N4_3Start.eta_continuous h4
    have hD : IsOpen (IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track (σ ω))) := by
      rw [sdiff_self_inter]
      exact isOpen_off_track hη (σ ω)
    have := hΓp ω
    refine ⟨hΓp ω, charFun_of_comb
      (fun φ ψ hψ => tendsto_greenCov_test hC hD sdiff_subset hψ) fun c => ?_⟩
    rw [h1 c, h2 c, ← h3]
  · -- the mean is the limit of the predictable sums
    intro φ
    refine (tendsto_predictableSum_ev hE hσ' φ).congr_right ?_
    filter_upwards [hJI φ, hM φ] with ω h1 h2
    have h3 : against (w.mean q) φ = meanD w q φ := (meanD_apply w q φ).symm
    rw [h1, h2, h3]
    ring
  · -- null events of the stopped stage and the field
    intro Y _ g hg E hE'
    set S : Ω → Stage := fun ω => stopSt (stopF (fun t => etaC X t ω) (σ ω)) (σ ω) with hSdef
    have hSm : Measurable[hσ'.measurableSpace] S := measurable_stopped_stage hE hG.meas hreg hσ'
    have hSe : ∀ᵐ ω ∂P, S ω = cutSt (X ω) (σ ω) := by
      filter_upwards [hreg] with ω hω
      have hη := N4_3Start.eta_continuous hω
      have e : (fun t => etaC X t ω) = (X ω).η := funext fun t => etaC_eq hη t
      simp only [hSdef, cutSt, e]
    have h1 : (ρ.map fun x => (f x, x.2)) {p | (g (cutSt (X p.1) (σ p.1)), p.2) ∈ E} =
        (ρ.map fun x => (f x, x.2)) {p | (g (S p.1), p.2) ∈ E} := by
      refine measure_congr ?_
      have h2 := hSe
      rw [← hR1] at h2
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2] with p hp
      show ((g (cutSt (X p.1) (σ p.1)), p.2) ∈ E) = ((g (S p.1), p.2) ∈ E)
      rw [hp]
    have hm : MeasurableSet {p : Ω × HField | (g (S p.1), p.2) ∈ E} :=
      (((hg.comp (hSm.mono hle le_rfl)).comp measurable_fst).prodMk measurable_snd) hE'
    rw [h1, Measure.map_apply hpm hm]
    refine (hΓn (fun ω => g (S ω)) (hg.comp hSm) E hE').trans ?_
    refine ⟨fun h => ?_, fun h => ?_⟩
    · filter_upwards [h, hSe] with ω h2 h3
      rw [← h3]; exact h2
    · filter_upwards [h, hSe] with ω h2 h3
      rw [h3]; exact h2

end IGBlueprint.Lib.N4_1Kernel
