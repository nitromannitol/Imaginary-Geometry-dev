import IGBlueprint.Fields
import LQGMetric.Field.StandardBorelTest

/-! Uniform convergence of all test derivatives on a common compact
implies convergence of actual distribution pairings. This is the
pathwise continuity used in the smoothed analytic-curve process. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Distributions

namespace IGBlueprint.Lib.N76_1TestContinuity

/-- The topology of the fixed-support test space is precisely the
initial topology of the bounded derivative maps. -/
theorem tendsto_test_of_uniform_jets {A : Type*} {l : Filter A} {K : Compacts ℂ}
    {φ : A → 𝓓^{⊤}_{K}(ℂ,ℝ)} {ψ : 𝓓^{⊤}_{K}(ℂ,ℝ)}
    (h : ∀ (i : ℕ) (ε : ℝ), 0<ε → ∀ᶠ a in l,∀ z∈(K:Set ℂ),
      dist (iteratedFDeriv ℝ i (φ a) z) (iteratedFDeriv ℝ i ψ z)≤ε) :
    Tendsto φ l (𝓝 ψ) := by
  change Filter.map φ l≤@nhds _ (⨅ i : ℕ,TopologicalSpace.induced
    (ContDiffMapSupportedIn.structureMapLM ℝ ⊤ i) inferInstance) ψ
  rw [nhds_iInf]
  apply le_iInf
  intro i
  rw [nhds_induced]
  change Tendsto φ l (Filter.comap (ContDiffMapSupportedIn.structureMapLM ℝ ⊤ i)
    (𝓝 (ContDiffMapSupportedIn.structureMapLM ℝ ⊤ i ψ)))
  rw [tendsto_comap_iff]
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [h i (ε/2) (by positivity)] with a ha
  have hb : dist (ContDiffMapSupportedIn.structureMapLM ℝ ⊤ i (φ a))
      (ContDiffMapSupportedIn.structureMapLM ℝ ⊤ i ψ)≤ε/2 := by
    apply (BoundedContinuousFunction.dist_le (by positivity : 0≤ε/2)).2
    intro z
    simp only [ContDiffMapSupportedIn.structureMapLM_top_apply]
    by_cases hz : z∈(K:Set ℂ)
    · exact ha z hz
    · rw [(φ a).iteratedFDeriv_zero_on_compl hz,ψ.iteratedFDeriv_zero_on_compl hz,dist_self]
      positivity
  exact hb.trans_lt (by linarith)

/-- Every actual distribution, without an almost-sure modification,
reads the limiting test pairing on a compact support. -/
theorem tendsto_pairing_of_uniform_jets {A : Type*} {l : Filter A} {U : Window} {K : Compacts ℂ}
    (hK : (K : Set ℂ)⊆U) (g : Fld U) {φ : A → 𝓓^{⊤}_{K}(ℂ,ℝ)} {ψ : 𝓓^{⊤}_{K}(ℂ,ℝ)}
    (h : ∀ (i : ℕ) (ε : ℝ),0<ε → ∀ᶠ a in l,∀ z∈(K:Set ℂ),
      dist (iteratedFDeriv ℝ i (φ a) z) (iteratedFDeriv ℝ i ψ z)≤ε) :
    Tendsto (fun a=>g (TestFunction.ofSupportedIn hK (φ a))) l (𝓝 (g (TestFunction.ofSupportedIn hK ψ))) :=
  (((map_continuous g).comp (TestFunction.ofSupportedInCLM ℝ hK).continuous).tendsto ψ).comp
    (tendsto_test_of_uniform_jets h)

end IGBlueprint.Lib.N76_1TestContinuity

#print axioms IGBlueprint.Lib.N76_1TestContinuity.tendsto_test_of_uniform_jets
#print axioms IGBlueprint.Lib.N76_1TestContinuity.tendsto_pairing_of_uniform_jets
