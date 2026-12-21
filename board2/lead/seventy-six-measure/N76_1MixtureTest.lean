import Mathlib.Topology.ContinuousMap.Bounded.Normed
import IGBlueprint.Lib.N76_1BumpJets
import IGBlueprint.Lib.N76_1TestAverage
import IGBlueprint.Lib.N76_1TargetDensity

/-! Derivatives of the actual smooth distribution-test mixture are
obtained by integrating the same translated bump derivatives over the
original two independent angle and source-displacement parameters. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Distributions Classical

namespace IGBlueprint.Lib.N76_1MixtureTest

open N76_1BumpJets N76_1CircleRead N76_1TargetSmooth N76_1TestAverage

private theorem integrable_on_compact {A E : Type*} [MetricSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup E]
    (μ : Measure A) [IsFiniteMeasure μ] (f : A→E) (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))

/-- The common compact test space permits evaluation of the averaged
bounded derivative maps pointwise, and Fubini gives the actual mixture. -/
theorem mixture_jets {A B : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : Compacts ℂ} {s : ℝ} (hs : 0 < s) (M : A×B→ℂ) (hM : Measurable M)
    (φ : A→𝓓^{⊤}_{K}(ℂ,ℝ)) (hφc : Continuous φ) (ψ : 𝓓^{⊤}_{K}(ℂ,ℝ))
    (hφ : ∀ a z,φ a z=targetKernel s (ν.map (fun b=>M (a,b))) z)
    (hψ : ∀ z,ψ z=targetKernel s ((μ.prod ν).map M) z) (i : ℕ) :
    ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i ψ =
      ∫ a,ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (φ a)∂μ := by
  letI : NormedAddCommGroup (BoundedContinuousFunction ℂ (ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ) ℝ)) :=
    BoundedContinuousFunction.instNormedAddCommGroup
  letI : NormedSpace ℝ (BoundedContinuousFunction ℂ (ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ) ℝ)) :=
    BoundedContinuousFunction.instNormedSpace
  let L := ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (K:=K) (E:=ℂ) (F:=ℝ)
  have hLc : Continuous (L ∘ φ) := L.continuous.comp hφc
  have hLI := integrable_on_compact μ (L ∘ φ) hLc
  apply BoundedContinuousFunction.ext
  intro z
  let ev : BoundedContinuousFunction ℂ (ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ) ℝ) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ) ℝ := BoundedContinuousFunction.evalCLM ℝ z
  have hEval := ev.integral_comp_comm hLI
  change (∫ a,L (φ a) z∂μ)=(∫ a,L (φ a)∂μ) z at hEval
  change L ψ z=(∫ a,L (φ a)∂μ) z
  rw [←hEval]
  simp only [L,ContDiffMapSupportedIn.structureMapCLM_top_apply]
  rw [show (ψ:ℂ→ℝ)=targetKernel s ((μ.prod ν).map M) from funext hψ,target_jet (μ.prod ν) hM hs]
  let J (w : ℂ) := iteratedFDeriv ℝ i (scaledBump s) w
  let F (p : A×B) := J (z-M p)
  have hJc : Continuous J := ((scaledBump_smooth s).iteratedFDeriv_right (m:=0) (by simp)).continuous
  obtain ⟨C,hC⟩ := hJc.bounded_above_of_compact_support ((scaledBump_compact hs).iteratedFDeriv i)
  have hFI : Integrable F (μ.prod ν) := Integrable.of_bound
    ((hJc.comp (continuous_const.sub continuous_id)).stronglyMeasurable.comp_measurable hM).aestronglyMeasurable C
    (ae_of_all _ fun _=>hC _)
  change (∫ p,F p∂μ.prod ν)=_
  rw [integral_prod F hFI]
  apply integral_congr_ae
  apply ae_of_all
  intro a
  change (∫ b,F (a,b)∂ν)=iteratedFDeriv ℝ i (φ a:ℂ→ℝ) z
  rw [show (φ a:ℂ→ℝ)=targetKernel s (ν.map (fun b=>M (a,b))) from funext (hφ a)]
  exact (target_jet ν (M:=fun b=>M (a,b)) (hM.comp measurable_prodMk_left) hs i z).symm

/-- The literal pairing of a smooth mixture equals the parameter average
of the original literal component pairings, for every distribution. -/
theorem mixture_pairing {A B : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U : Window} {K : Compacts ℂ} (hK : (K:Set ℂ)⊆U) (g : Fld U)
    {s : ℝ} (hs : 0 < s) (M : A×B→ℂ) (hM : Measurable M)
    (φ : A→𝓓^{⊤}_{K}(ℂ,ℝ)) (hφc : Continuous φ) (ψ : 𝓓^{⊤}_{K}(ℂ,ℝ))
    (hφ : ∀ a z,φ a z=targetKernel s (ν.map (fun b=>M (a,b))) z)
    (hψ : ∀ z,ψ z=targetKernel s ((μ.prod ν).map M) z) :
    g (TestFunction.ofSupportedIn hK ψ)=∫ a,g (TestFunction.ofSupportedIn hK (φ a))∂μ :=
  pairing_average hK g φ hφc ψ (mixture_jets μ ν hs M hM φ hφc ψ hφ hψ)

end IGBlueprint.Lib.N76_1MixtureTest

#print axioms IGBlueprint.Lib.N76_1MixtureTest.mixture_jets
#print axioms IGBlueprint.Lib.N76_1MixtureTest.mixture_pairing
