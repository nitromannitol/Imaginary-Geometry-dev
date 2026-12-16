import IGBlueprint.Lib.N2_2Act8
import IGBlueprint.Lib.N2_2Ref4
import IGBlueprint.Lib.N2_2Fam
import InteractingSLE.Spec.Coupling.CompactFamily

/-!
# Node 2.2, item 6: the reference coupling is sampled at protected stops

The reference coupling `μ = (P ⊗ γ) ∘ (p ↦ (p.1, href p))⁻¹` of the driving law and the reference field. At a stop
`s` protected for every test supported in a compact set `K ⊇ U`, it is **sampled** in Leo's sense
(`isSampledCoupling_ref`): for `ψ` supported in `U` and `A₀` known at `s`,
  `∫_{A₀ × 𝒟'} e^{i x(ψ)} dμ = ∫_{A₀} exp(i ∫ 𝔥_s ψ − E_s(ψ)/2) dP`.
It combines the kernel of the reference field (`setIntegral_href`) with the active mean `C_s = m(ψ) − I_s(ψ)`
(`IsProt.cmT_eq`) and `E_s(ψ) = vcov_s(ψ, ψ)` (`IsProt.energy_eq_vcov`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **A protected stop with its good set**, from protection almost surely. -/
theorem exists_isProt (hC : SignedCoupling q w P F X B h) {ψ : HTest} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (filt F P) fun ω => (σ ω : WithTop ℝ≥0)) {δ R N : ℝ} (hδ : 0 < δ)
    (hpr : ∀ᵐ ω ∂P, IsTestProtected (drvW X) (drvL w X) (drvR w X) B (drvζ X) ψ σ δ R N ω) :
    ∃ G, IsProt P F q w X B ψ σ G δ R N := by
  obtain ⟨G₀, -, hG₀c, hG₀0, hG₀g⟩ := exists_goodSet (isIntegratedSLEEvolution_usualAugmentation (evol hC)) hpr
  obtain ⟨hgm, hgc, -⟩ := goodSet_spec hC
  obtain ⟨hcm, hcc, -⟩ := contSet_spec hC
  set S := goodSet P X ∩ contSet P B with hS
  have hSc : P Sᶜ = 0 := by
    rw [hS, compl_inter]
    exact measure_union_null hgc hcc
  have hS0 : MeasurableSet[filt F P 0] S := by
    have h1 : MeasurableSet[filt F P 0] Sᶜ :=
      measurableSet_usualAugmentation_of_null (hgm.inter hcm).compl hSc 0
    simpa using h1.compl
  rw [nullAugmented_usualAugmentation] at hG₀0
  refine ⟨G₀ ∩ S, ⟨hσ, hG₀0.inter hS0, ?_, fun ω hω => hG₀g ω hω.1, fun ω hω => hω.2, hδ⟩⟩
  rw [compl_inter]
  exact measure_union_null hG₀c hSc

/-- **The reference coupling** of the driving law and the reference field. -/
def refμ (hC : SignedCoupling q w P F X B h) : Measure (Ω × HField) :=
  (P.prod N2_2Noise.gam).map fun p => (p.1, href hC p)

theorem measurable_refPair (hC : SignedCoupling q w P F X B h) :
    Measurable fun p : Ω × (ℕ → ℝ) => (p.1, href hC p) :=
  measurable_fst.prodMk (measurable_href hC)

theorem refμ_map_fst (hC : SignedCoupling q w P F X B h) : (refμ hC).map Prod.fst = P := by
  have : IsProbabilityMeasure P := hC.1
  rw [refμ, Measure.map_map measurable_fst (measurable_refPair hC)]
  exact Measure.map_fst_prod.trans (by simp)

instance (hC : SignedCoupling q w P F X B h) : IsProbabilityMeasure (refμ hC) := by
  have : IsProbabilityMeasure P := hC.1
  rw [refμ]
  exact ⟨by rw [Measure.map_apply (measurable_refPair hC) MeasurableSet.univ]; simp⟩

/-- Integrals over cylinders `A₀ × 𝒟'` of the reference coupling. -/
theorem setIntegral_refμ (hC : SignedCoupling q w P F X B h) {A₀ : Set Ω} (hA₀ : MeasurableSet A₀)
    {f : HField → ℂ} (hf : Measurable f) :
    ∫ p in Prod.fst ⁻¹' A₀, f p.2 ∂(refμ hC) =
      ∫ p in A₀ ×ˢ Set.univ, f (href hC p) ∂(P.prod N2_2Noise.gam) := by
  rw [refμ, setIntegral_map (f := fun p : Ω × HField => f p.2) (measurable_fst hA₀)
    (hf.comp measurable_snd).aestronglyMeasurable (measurable_refPair hC).aemeasurable, Set.prod_univ]
  rfl

/-- **The reference coupling is sampled at a protected stop.** -/
theorem isSampledCoupling_ref (hC : SignedCoupling q w P F X B h) (hq : 0 < q) {U K : Set ℂ}
    (hUK : U ⊆ K) {s : Ω → ℝ≥0}
    (hs : IsStoppingTime (usualAugmentation F P) fun ω => (s ω : WithTop ℝ≥0)) {δ R N : ℝ}
    (hδ : 0 < δ)
    (hprot : ∀ ψ : ℂ → ℝ, tsupport ψ ⊆ K →
      ∀ᵐ ω ∂P, IsTestProtected (drvW X) (drvL w X) (drvR w X) B (drvζ X) ψ s δ R N ω) :
    IsSampledCoupling q (drvW X) (uExt q w X) P U hs (refμ hC) := by
  intro ψ hψ A₀ hA₀
  obtain ⟨G, hp⟩ := exists_isProt hC hs hδ (hprot ψ (hψ.trans hUK))
  have hA₀m : MeasurableSet A₀ := hs.measurableSpace_le _ hA₀
  have hcf : Measurable fun x : HField => Complex.exp (Complex.I * (x ψ : ℂ)) :=
    Complex.measurable_exp.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp (LQGMetric.measurable_distOn_apply ψ)))
  rw [setIntegral_refμ hC hA₀m hcf, setIntegral_href hC hp.stopE_stop hA₀ ψ]
  refine setIntegral_congr_ae hA₀m ?_
  filter_upwards [hp.cmT_eq hC hq, hp.ae_mem] with ω h1 hω _
  have h2 := hp.energy_eq_vcov hω
  simp only [kexp, charGaussian, cfAt]
  have e1 : (∫ z, couplingMean q (fun s' : ℝ => drvW X s'.toNNReal ω) (s ω) (uExt q w X ω (s ω)) z * ψ z) =
      meanD w q ψ - ilimF hC hp.stopE_stop ψ ω := h1
  rw [e1, h2]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N2_2Integrand
