import IGBlueprint.Lib.N4_1Kernel
import IGBlueprint.Lib.N4_1DiffTwo

/-! # Node 11.1: one coupling with its conditional characters at all stops -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinKer

open IGBlueprint IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Kernel
open IGBlueprint.Lib.N2_2Integrand (vcov filt refμ href meanD refμ_map_fst)
open IGBlueprint.Lib.N4_1Diff (Ev)
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ}

/-- The covariance of the field off the path up to `t`. -/
def offCov (a : Stage) (t : ℝ≥0) (φ : HTest) : ℝ := greenCov (H \ (H ∩ a.track t)) φ φ

/-- `m` is the conditional mean of the field at the stop `σ`, up to null sets. -/
structure MeanAt (hE : Ev q w P F X β) (σ : Ω → ℝ≥0)
    (hσ : IsStoppingTime (filt F P) fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) (φ : HTest) (m : Ω → ℝ) :
    Prop where
  meas : Measurable[hσ.measurableSpace] m
  eq : ∀ᵐ ω ∂P, m ω = meanD w q φ - N4_1Diff.ilimF hE hσ φ ω

theorem exists_meanAt (hE : Ev q w P F X β) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (filt F P) fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) (φ : HTest) :
    ∃ m, MeanAt hE σ hσ φ m := by
  obtain ⟨J, hJ, hJ'⟩ := aesm_ilimF_ev hE hσ φ
  exact ⟨fun ω => meanD w q φ - J ω, hJ.measurable.const_sub _, hJ'.mono fun ω h => by rw [h]⟩

/-- **One coupling over a given evolution, with its conditional characters at all stops.** -/
theorem exists_kernel (hq : 0 < q) (hw : w.ordered) (hG : Good q w P F X β) :
    ∃ ρ : Measure (Ω × HField), IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = P ∧
      ρ.map (fun p => (X p.1, p.2)) = coupled q w ∧
      ∀ (σ : Ω → ℝ≥0) (hσ : IsStoppingTime (filt F P) fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)),
        (∀ᵐ ω ∂P, (σ ω : ℝ≥0∞) ≤ (X ω).life) → ∀ (φ : HTest) (m : Ω → ℝ),
          MeanAt (ev_of_good hG) σ hσ φ m → ∀ A, MeasurableSet[hσ.measurableSpace] A →
            ∫ p in Prod.fst ⁻¹' A, cexp (I * ((p.2 φ : ℝ) : ℂ)) ∂ρ =
              ∫ ω in A, charGaussian (m ω) (offCov (X ω) (σ ω) φ) ∂P := by
  have hP : IsProbabilityMeasure P := hG.evol.1
  have hE := ev_of_good hG
  have hreg : ∀ᵐ ω ∂P, (X ω).generated := hG.reg.mono fun _ h => h.2
  obtain ⟨μ, hμp, hμ, hC⟩ := exists_coupling hq hG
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
  have hS : SignedCoupling q w ρ (InteractingSLE.Coupling.filtrationFst
      (InteractingSLE.Coupling.filtrationFst F HField) HField) (fun x => X (f x))
      (fun t x => β t (f x)) fun x => x.2 :=
    ⟨hρp, N2_2Integrand.isOptionalHullCoupling_ref hC hq, hlift hE.2.2⟩
  have hXf : Measurable fun x => (X (f x), x.2) := (hG.meas.comp hf).prodMk measurable_snd
  have hlaw : ρ.map (fun x => (X (f x), x.2)) = coupled q w :=
    coupled_unique hq hw _ ⟨⟨_, inferInstance, ρ⟩, fun x => X (f x), fun x => x.2,
      ⟨hG.meas.comp hf, ⟨_, _, hS⟩, hlift hG.reg⟩, hXf.aemeasurable, rfl⟩
  have hpm : Measurable fun x : (Ω × HField) × HField => (f x, x.2) := hf.prodMk measurable_snd
  refine ⟨ρ.map fun x => (f x, x.2), (Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hpm]
    exact hfP
  · have hXm : Measurable fun p : Ω × HField => (X p.1, p.2) :=
      (hG.meas.comp measurable_fst).prodMk measurable_snd
    exact (Measure.map_map hXm hpm).trans hlaw
  intro σ hσ hσl φ m hm A hA
  have hle : hσ.measurableSpace ≤ mΩ := N2_2Integrand.stop_le hσ
  have hJ : Measurable fun ω => meanD w q φ - m ω := (hm.meas.mono hle le_rfl).const_sub _
  have h1 := setIntegral_ref hE hσ hμ hC hq hreg hσl (φ := φ) hJ
    (hm.eq.mono fun ω h => by
      show _ = meanD w q φ - m ω
      rw [h]; ring) hA
  have h2 := vcov_eq_greenCov_of_le hE hq hreg hσl
  have hVm : Measurable (vcov P X (fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) φ φ) :=
    (measurable_vcov_ev hE hσ φ φ).mono hle le_rfl
  have hkm : Measurable fun ω => charGaussian (m ω)
      (vcov P X (fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) φ φ ω) :=
    continuous_charGaussian.measurable.comp ((hm.meas.mono hle le_rfl).prodMk hVm)
  have h5 : Measurable fun p : Ω × HField => cexp (I * ((p.2 φ : ℝ) : ℂ)) :=
    (measurable_cexp_test φ).comp measurable_snd
  rw [setIntegral_map (f := fun p : Ω × HField => cexp (I * ((p.2 φ : ℝ) : ℂ)))
    (measurable_fst (hle _ hA)) h5.aestronglyMeasurable hpm.aemeasurable]
  refine (show _ = _ from h1).trans ?_
  have h3 : ∫ ω in A, charGaussian (m ω) (offCov (X ω) (σ ω) φ) ∂P =
      ∫ ω in A, charGaussian (m ω) (vcov P X (fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) φ φ ω) ∂P := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h2] with ω h
    show charGaussian _ _ = charGaussian _ _
    rw [h φ]
    rfl
  rw [h3]
  have h4 := setIntegral_map (μ := ρ) (g := f) (hle _ hA) hkm.aestronglyMeasurable hf.aemeasurable
  rw [hfP] at h4
  rw [h4]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show charGaussian (meanD w q φ - (meanD w q φ - m x.1.1)) _ = charGaussian (m x.1.1) _
  rw [sub_sub_cancel]

end IGBlueprint.Lib.N11_1FinKer
