import IGBlueprint.Lib.CondKernelAe
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N42_1FinCond
import InteractingSLE.Spec.Restart.DomainMarkovKernel
import InteractingSLE.Spec.Exist.StagedKernel

/-!
# Node 42.1: conditional expectations in the fibers of an observation

Let `κ ω₀` be the regular conditional law given an observation `c`. For almost every `ω₀`, the
conditional expectation under `κ ω₀` given a further record `r` is the conditional expectation under
`P` given the pair `(c, r)` (`tower`, `tower_real`). Hence an identity for the conditional characters
given `r` in the fibers gives the same identity given `(c, r)` (`char_of_fibers`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5L InteractingSLE

variable {Ω C R : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace C]
  [StandardBorelSpace C] [MeasurableSpace R] [StandardBorelSpace R] {P : Measure Ω}
  [IsProbabilityMeasure P] {c : Ω → C} {r : Ω → R}

/-- The regular conditional law given an observation. -/
abbrev fib (P : Measure Ω) [IsFiniteMeasure P] (c : Ω → C) (ω₀ : Ω) : Measure Ω :=
  condExpKernel P (observed c) ω₀

/-- **Conditioning in a fiber.** -/
theorem tower (hc : Measurable c) (hr : Measurable r) {f : Ω → ℂ} (hf : Integrable f P) :
    ∀ᵐ ω₀ ∂P, (fib P c ω₀)[f | observed r] =ᵐ[fib P c ω₀] P[f | observed fun ω => (c ω, r ω)] := by
  have hcr : Measurable fun ω => (c ω, r ω) := hc.prodMk hr
  have h1 : observed c ≤ observed fun ω => (c ω, r ω) := by
    have h := comap_measurable (m := (inferInstance : MeasurableSpace (C × R))) (fun ω => (c ω, r ω))
    exact (measurable_fst.comp h).comap_le
  have h2 : observed r ≤ observed fun ω => (c ω, r ω) := by
    have h := comap_measurable (m := (inferInstance : MeasurableSpace (C × R))) (fun ω => (c ω, r ω))
    exact (measurable_snd.comp h).comap_le
  set G := P[f | observed fun ω => (c ω, r ω)] with hG
  have hGs : StronglyMeasurable[observed fun ω => (c ω, r ω)] G := stronglyMeasurable_condExp
  obtain ⟨g, hg, hgG⟩ := hGs.measurable.exists_eq_measurable_comp
  have hGi : Integrable G P := integrable_condExp
  have hae := Restart.DomainMarkov.ae_forall_setIntegral_condExpKernel_eq (P := P) h1 hcr.comap_le hf hGi
    (Filter.EventuallyEq.rfl) (A := fun s : Finset ℕ => r ⁻¹' AeFactor.piGen R s)
    (fun s => h2 _ ⟨_, AeFactor.measurableSet_piGen s, rfl⟩)
  filter_upwards [hae, Exist.Staged.ae_ae_eq_of_comap (P := P) hc, hf.condExpKernel_ae (m := observed c),
    hGi.condExpKernel_ae (m := observed c)] with ω₀ a1 a2 a3 a4
  have hGr : G =ᵐ[fib P c ω₀] fun ω => g (c ω₀, r ω) := by
    filter_upwards [a2] with ω h
    rw [hgG, Function.comp_apply, h]
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hr.comap_le a3 (fun s _ _ => a4.integrableOn) ?_ ?_
  · intro s hs _
    refine (Restart.DomainMarkov.setIntegral_eq_of_isPiSystem a3 a4 hr.comap_le
      (S := range fun s : Finset ℕ => r ⁻¹' AeFactor.piGen R s) ?_ ?_ ?_ ?_ hs).symm
    · have := congrArg (MeasurableSpace.comap r) (AeFactor.generateFrom_piGen (Y := R))
      rw [MeasurableSpace.comap_generateFrom] at this
      refine this.trans (congrArg _ ?_)
      rw [← range_comp]
      rfl
    · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne
      obtain ⟨u, hu⟩ := AeFactor.isPiSystem_piGen (Y := R) _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
        (by
          obtain ⟨ω, h1, h2⟩ := hne
          exact ⟨r ω, h1, h2⟩)
      exact ⟨u, by simp only [hu, preimage_inter]⟩
    · have := a1 ∅
      simpa [AeFactor.piGen_empty] using this
    · rintro _ ⟨s, rfl⟩
      exact a1 s
  · refine AEStronglyMeasurable.congr ?_ hGr.symm
    exact ((hg.comp (measurable_const.prodMk (comap_measurable r))).stronglyMeasurable).aestronglyMeasurable

theorem tower_real (hc : Measurable c) (hr : Measurable r) {f : Ω → ℝ} (hf : Integrable f P) :
    ∀ᵐ ω₀ ∂P, (fib P c ω₀)[f | observed r] =ᵐ[fib P c ω₀] P[f | observed fun ω => (c ω, r ω)] := by
  have h1 := tower hc hr (f := fun ω => (f ω : ℂ)) hf.ofReal
  have h2 := CondKernelAe.ae_ae_condExpKernel (m := observed c)
    (Complex.ofRealCLM.comp_condExp_comm (m := observed fun ω => (c ω, r ω)) hf)
  filter_upwards [h1, h2, hf.condExpKernel_ae (m := observed c)] with ω₀ a1 a2 a3
  have a4 := Complex.ofRealCLM.comp_condExp_comm (μ := fib P c ω₀) (m := observed r) a3
  filter_upwards [a1, a2, a4] with ω b1 b2 b3
  have h3 : ((fib P c ω₀)[f | observed r] ω : ℂ) = (P[f | observed fun ω => (c ω, r ω)] ω : ℂ) :=
    (b3.trans b1).trans b2.symm
  exact_mod_cast h3

/-- **From the fibers to the pair.** -/
theorem char_of_fibers (hc : Measurable c) (hr : Measurable r) {f : Ω → ℂ} (hf : Integrable f P)
    {u : Ω → ℝ} (hu : Integrable u P) {v : Ω → ℝ} (hv : AEMeasurable v P)
    (h : ∀ᵐ ω₀ ∂P, (fib P c ω₀)[f | observed r] =ᵐ[fib P c ω₀]
      fun ω => charGaussian ((fib P c ω₀)[u | observed r] ω) (v ω)) :
    P[f | observed fun ω => (c ω, r ω)] =ᵐ[P]
      fun ω => charGaussian (P[u | observed fun ω => (c ω, r ω)] ω) (v ω) := by
  have hm : Measurable fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed c) ?_ ?_
  · have h1 : AEMeasurable (P[f | observed fun ω => (c ω, r ω)]) P :=
      integrable_condExp.aestronglyMeasurable.aemeasurable
    have h2 : AEMeasurable (P[u | observed fun ω => (c ω, r ω)]) P :=
      integrable_condExp.aestronglyMeasurable.aemeasurable
    exact (nullMeasurableSet_eq_fun h1 (hm.comp_aemeasurable (h2.prodMk hv))).compl
  · filter_upwards [h, tower hc hr hf, tower_real hc hr hu] with ω₀ a1 a2 a3
    filter_upwards [a1, a2, a3] with ω b1 b2 b3
    rw [← b2, b1, b3]

/-- The same on an event, for a known right side. -/
theorem known_of_fibers (hc : Measurable c) (hr : Measurable r) {f : Ω → ℂ} (hf : Integrable f P)
    {v : Ω → ℂ} (hv : AEMeasurable v P) {E : Set Ω} (hE : NullMeasurableSet E P)
    (h : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂fib P c ω₀, ω ∈ E → (fib P c ω₀)[f | observed r] ω = v ω) :
    ∀ᵐ ω ∂P, ω ∈ E → P[f | observed fun ω => (c ω, r ω)] ω = v ω := by
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed c) ?_ ?_
  · have h1 : AEMeasurable (P[f | observed fun ω => (c ω, r ω)]) P :=
      integrable_condExp.aestronglyMeasurable.aemeasurable
    have h2 := hE.inter (nullMeasurableSet_eq_fun h1 hv).compl
    refine h2.congr (Eventually.of_forall fun ω => ?_)
    simp only [eq_iff_iff]
    constructor
    · rintro ⟨h3, h4⟩ h5; exact h4 (h5 h3)
    · intro h3; exact (Classical.not_imp.1 h3)
  · filter_upwards [h, tower hc hr hf] with ω₀ a1 a2
    filter_upwards [a1, a2] with ω b1 b2 b3
    rw [← b2, b1 b3]

end IGBlueprint.Lib.N42_1Fin
