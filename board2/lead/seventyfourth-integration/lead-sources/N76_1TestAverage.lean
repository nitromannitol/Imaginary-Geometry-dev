import IGBlueprint.Lib.N76_1TestContinuity
import IGBlueprint.Lib.N76_1SimpleMesh
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Finite integration sums in a common compact test space allow every
actual distribution pairing to pass through a continuous average. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric TopologicalSpace
open scoped Classical Distributions

namespace IGBlueprint.Lib.N76_1TestAverage

open N76_1SimpleMesh N76_1TestContinuity

variable {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsProbabilityMeasure μ]

/-- The finite cell approximations converge after any continuous
Banach-valued reading, with the same chosen approximations for all maps. -/
theorem integral_mesh_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : A→E) (hf : Continuous f) (s : ℕ→SimpleFunc A A)
    (hs : ∀ n a,dist (s n a) a<((n:ℝ)+1)⁻¹) :
    Tendsto (fun n=>∫ a,f (s n a)∂μ) atTop (𝓝 (∫ a,f a∂μ)) := by
  have hfInt : Integrable f μ := hf.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport f) (subset_univ _))
  have hsInt (n : ℕ) : Integrable (fun a=>f (s n a)) μ := (SimpleFunc.map f (s n)).integrable_of_isFiniteMeasure
  have huc := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hf)
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := huc (ε/2) (by positivity)
  have ht : Tendsto (fun n : ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  filter_upwards [ht.eventually (Iio_mem_nhds hδ)] with n hn
  rw [dist_eq_norm,←integral_sub (hsInt n) hfInt]
  have hb := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun a=>f (s n a)-f a)
    (C:=ε/2) (ae_of_all _ fun a=>by rw [←dist_eq_norm]; exact (hu ((hs n a).trans hn)).le)
  have hc : ε/2 * μ.real univ < ε := by simp; linarith
  exact hb.trans_lt hc

/-- If a smooth compactly supported test has all the derivatives of a
continuous average, its actual pairing is the average of the actual
pairings. The proof uses a common finite integration mesh. -/
theorem pairing_average {U : Window} {K : Compacts ℂ} (hK : (K:Set ℂ)⊆U)
    (g : Fld U) (φ : A→𝓓^{⊤}_{K}(ℂ,ℝ)) (hφ : Continuous φ)
    (ψ : 𝓓^{⊤}_{K}(ℂ,ℝ))
    (hψ : ∀ i : ℕ, ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i ψ =
      ∫ a,ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (φ a)∂μ) :
    g (TestFunction.ofSupportedIn hK ψ)=∫ a,g (TestFunction.ofSupportedIn hK (φ a))∂μ := by
  classical
  choose s hs using fun n : ℕ=>exists_simple_mesh (A:=A) (show 0<((n:ℝ)+1)⁻¹ by positivity)
  let T (n : ℕ) : 𝓓^{⊤}_{K}(ℂ,ℝ) := ∑ x∈(s n).range,μ.real ((s n) ⁻¹' {x}) • φ x
  have ht (i : ℕ) : Tendsto (fun n=>ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (T n)) atTop
      (𝓝 (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i ψ)) := by
    let L := ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (K:=K) (E:=ℂ) (F:=ℝ)
    have hl := integral_mesh_limit (μ:=μ) (L ∘ φ) (L.continuous.comp hφ) s hs
    have he (n : ℕ) : L (T n)=∫ a,L (φ (s n a))∂μ := by
      change L (T n)=∫ a,(L ∘ φ) ((s n) a)∂μ
      rw [integral_simple_composition (μ:=μ) (s n) (L ∘ φ)]
      simp [T,map_sum,map_smul]
    simpa only [←he,hψ i,Function.comp_apply,L] using hl
  have hj : ∀ (i : ℕ) (ε : ℝ),0<ε→∀ᶠ n in atTop,∀ z∈(K:Set ℂ),
      dist (iteratedFDeriv ℝ i (T n) z) (iteratedFDeriv ℝ i ψ z)≤ε := by
    intro i ε hε
    filter_upwards [Metric.tendsto_nhds.1 (ht i) ε hε] with n hn
    intro z hz
    have he := (BoundedContinuousFunction.dist_le hε.le).1 hn.le z
    simpa only [ContDiffMapSupportedIn.structureMapCLM_top_apply] using he
  have hpair := tendsto_pairing_of_uniform_jets hK g (φ:=T) (ψ:=ψ) hj
  let l : 𝓓^{⊤}_{K}(ℂ,ℝ)→L[ℝ] ℝ := g.comp (TestFunction.ofSupportedInCLM ℝ hK)
  have hl := integral_mesh_limit (μ:=μ) (l ∘ φ) (l.continuous.comp hφ) s hs
  have he (n : ℕ) : l (T n)=∫ a,l (φ (s n a))∂μ := by
    change l (T n)=∫ a,(l ∘ φ) ((s n) a)∂μ
    rw [integral_simple_composition (μ:=μ) (s n) (l ∘ φ)]
    simp [T,map_sum,map_smul]
  have hlim : Tendsto (fun n=>l (T n)) atTop (𝓝 (∫ a,l (φ a)∂μ)) := by
    exact hl.congr (fun n=> (he n).symm)
  exact tendsto_nhds_unique hpair hlim

end IGBlueprint.Lib.N76_1TestAverage

#print axioms IGBlueprint.Lib.N76_1TestAverage.integral_mesh_limit
#print axioms IGBlueprint.Lib.N76_1TestAverage.pairing_average
