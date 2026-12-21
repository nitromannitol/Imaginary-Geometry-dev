import IGBlueprint.Lib.N76_1ApproxIdentity
import IGBlueprint.Lib.N76_1TestAverage

/-! Passing a literal compact-test pairing through a continuous family
of smoothed probes and then letting the common target width vanish.
The argument is deterministic for every distribution. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Distributions Classical

namespace IGBlueprint.Lib.N76_1AverageIdentification

open N76_1ApproxIdentity N76_1TestAverage

/-- On one compact support, smoothed test averages identify the actual
original distribution pairing with the limiting scalar integral. -/
theorem identify_average {U : Window} {K : Compacts ℂ} (hK : (K:Set ℂ)⊆U) (g : Fld U)
    {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (φ : 𝓓^{⊤}_{K}(ℂ,ℝ)) (ψ : ℕ→𝓓^{⊤}_{K}(ℂ,ℝ))
    (ν : ℕ→Measure ℂ) [∀ n,IsProbabilityMeasure (ν n)]
    {δ : ℕ→ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hν : ∀ n,∀ᵐ y∂ν n,‖y‖≤δ n)
    (hψ : ∀ n z,ψ n z=∫ y,φ (z-y)∂ν n)
    (p : ℕ→A→𝓓^{⊤}_{K}(ℂ,ℝ)) (hp : ∀ n,Continuous (p n))
    (hjet : ∀ n i,ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (ψ n)=
      ∫ a,ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (p n a)∂μ)
    (f : A→ℝ) (hf : Continuous f)
    (hlim : ∀ ε : ℝ,0<ε→∀ᶠ n in atTop,∀ a,dist (g (TestFunction.ofSupportedIn hK (p n a))) (f a)≤ε) :
    g (TestFunction.ofSupportedIn hK φ)=∫ a,f a∂μ := by
  have hpair := pairing_limit hK g ν hδ hν φ ψ hψ
  have he (n : ℕ) : g (TestFunction.ofSupportedIn hK (ψ n))=
      ∫ a,g (TestFunction.ofSupportedIn hK (p n a))∂μ :=
    pairing_average (μ:=μ) hK g (p n) (hp n) (ψ n) (hjet n)
  have hlimI : Tendsto (fun n=>∫ a,g (TestFunction.ofSupportedIn hK (p n a))∂μ) atTop (𝓝 (∫ a,f a∂μ)) := by
    let F (n : ℕ) (a : A) := g (TestFunction.ofSupportedIn hK (p n a))
    have hFc (n : ℕ) : Continuous (F n) :=
      (map_continuous g).comp ((TestFunction.ofSupportedInCLM ℝ hK).continuous.comp (hp n))
    have hi : Integrable f μ := hf.integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport f) (subset_univ _))
    have hI (n : ℕ) : Integrable (F n) μ := (hFc n).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport (F n)) (subset_univ _))
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hlim (ε/2) (by positivity)] with n hn
    change dist (∫ a,F n a∂μ) (∫ a,f a∂μ)<ε
    rw [dist_eq_norm,←integral_sub (hI n) hi]
    have hb : ∀ᵐ a∂μ,‖F n a-f a‖≤ε/2 := ae_of_all _ (fun a=>by rw [←dist_eq_norm];exact hn a)
    have hbound : ‖∫ a,F n a-f a∂μ‖≤ε/2 := by simpa using norm_integral_le_of_norm_le_const hb
    exact hbound.trans_lt (half_lt_self hε)
  exact tendsto_nhds_unique hpair (hlimI.congr fun n=>(he n).symm)

end IGBlueprint.Lib.N76_1AverageIdentification

#print axioms IGBlueprint.Lib.N76_1AverageIdentification.identify_average
