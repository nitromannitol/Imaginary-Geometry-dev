import IGBlueprint.Fields
import LQGMetric.Field.Measurable
import LQGMetric.Field.StandardBorelTest
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped Distributions

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

local instance (i : ℕ) : MeasurableSpace (ℂ [×i]→L[ℝ] ℝ) := borel _

local instance (i : ℕ) : BorelSpace (ℂ [×i]→L[ℝ] ℝ) := ⟨rfl⟩

private theorem isEmbedding_testJets (K : Compacts ℂ) :
    IsEmbedding (fun f : 𝓓^{⊤}_{K}(ℂ, ℝ) => fun i : ℕ => LQGMetric.derivOnK K i f) where
  eq_induced := by
    change (⨅ i : ℕ, TopologicalSpace.induced
      (ContDiffMapSupportedIn.structureMapLM ℝ ⊤ i) inferInstance) =
      TopologicalSpace.induced _ (⨅ i : ℕ, TopologicalSpace.induced
        (fun a : (∀ j : ℕ, C((K : Set ℂ), ℂ [×j]→L[ℝ] ℝ)) => a i) inferInstance)
    simp only [induced_iInf, induced_compose, Function.comp_def]
    congr 1
    funext i
    exact LQGMetric.induced_eq_of_dist_eq _ _ (LQGMetric.dist_derivOnK K i)
  injective := by
    intro f g h
    ext z
    by_cases hz : z ∈ (K : Set ℂ)
    · have h0 := congrArg (fun a : ∀ i : ℕ, C((K : Set ℂ), ℂ [×i]→L[ℝ] ℝ) =>
        a 0 ⟨z, hz⟩ (fun _ => 0)) h
      simpa only [LQGMetric.derivOnK, ContinuousMap.coe_mk, iteratedFDeriv_zero_apply] using h0
    · exact (f.zero_on_compl hz).trans (g.zero_on_compl hz).symm

/-- The evaluation of an observed distribution against a varying test with fixed compact support
is Borel when every derivative of the test is a Borel function of its parameter at each point. -/
theorem measurable_pairing_of_testJets {Ω : Type} [MeasurableSpace Ω] {U : Window}
    {K : Compacts ℂ} (hK : (K : Set ℂ) ⊆ U) (φ : Ω → 𝓓^{⊤}_{K}(ℂ, ℝ))
    (h : ∀ (i : ℕ) (z : (K : Set ℂ)), Measurable fun ω => iteratedFDeriv ℝ i (φ ω) z) :
    Measurable fun p : Fld U × Ω => p.1 (TestFunction.ofSupportedIn hK (φ p.2)) := by
  let E := 𝓓^{⊤}_{K}(ℂ, ℝ)
  borelize E
  letI : MetrizableSpace E := (isEmbedding_testJets K).metrizableSpace
  have hjet : Measurable (fun ω i => LQGMetric.derivOnK K i (φ ω)) := by
    refine measurable_pi_iff.2 fun i => ContinuousMap.measurable_iff_eval.2 fun z => ?_
    exact h i z
  have hφ : Measurable φ := by
    rw [BorelSpace.measurable_eq (α := E), (isEmbedding_testJets K).eq_induced, borel_comap]
    rw [measurable_iff_comap_le, MeasurableSpace.comap_comp]
    rw [← BorelSpace.measurable_eq (α := (∀ i : ℕ, C((K : Set ℂ), ℂ [×i]→L[ℝ] ℝ)))]
    exact hjet.comap_le
  have hp : Measurable (Function.uncurry fun (f : E) (H : Fld U) => H (TestFunction.ofSupportedIn hK f)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun H => (map_continuous H).comp (TestFunction.ofSupportedInCLM ℝ hK).continuous)
      (fun _ => LQGMetric.measurable_distOn_apply _)
  exact hp.comp ((hφ.comp measurable_snd).prodMk measurable_fst)

private theorem measurable_fderiv_at_point {Ω F : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {g : Ω → ℂ → F}
    (hg : ∀ z, Measurable fun ω => g ω z) (hd : ∀ ω, Differentiable ℝ (g ω)) (z : ℂ) :
    Measurable fun ω => fderiv ℝ (g ω) z := by
  let A := fun L : ℂ →L[ℝ] F => (L 1, L Complex.I)
  have hA : Measurable A := (ContinuousLinearMap.measurable_apply 1).prodMk
    (ContinuousLinearMap.measurable_apply Complex.I)
  have hAi : Function.Injective A := by
    intro L M h
    ext w
    have he : w.re • (1 : ℂ) + w.im • Complex.I = w := by
      simpa [Algebra.smul_def] using Complex.re_add_im w
    have h₁ : L 1 = M 1 := congrArg Prod.fst h
    have hI : L Complex.I = M Complex.I := congrArg Prod.snd h
    calc
      L w = L (w.re • 1 + w.im • Complex.I) := congrArg L he.symm
      _ = w.re • M 1 + w.im • M Complex.I := by rw [map_add, map_smul, map_smul, h₁, hI]
      _ = M (w.re • 1 + w.im • Complex.I) := by rw [map_add, map_smul, map_smul]
      _ = M w := congrArg M he
  refine (hA.measurableEmbedding hAi).measurable_comp_iff.1 ?_
  have hf (v : ℂ) : Measurable fun ω => fderiv ℝ (g ω) z v := by
    refine measurable_of_tendsto_metrizable (f := fun n : ℕ => fun ω =>
      (n : ℝ) • (g ω (z + (n : ℝ)⁻¹ • v) - g ω z))
      (fun n => ((hg _).sub (hg z)).const_smul _) (tendsto_pi_nhds.2 fun ω => ?_)
    have hn : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := by
      simpa only [Real.norm_natCast] using (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (hd ω z).hasFDerivAt.lim v hn
  exact (hf 1).prodMk (hf Complex.I)

/-- For smooth functions on the plane, Borel measurability of evaluations at fixed points
passes to evaluation of each derivative. -/
theorem measurable_testJets_of_eval {Ω : Type} [MeasurableSpace Ω] {g : Ω → ℂ → ℝ}
    (hg : ∀ z, Measurable fun ω => g ω z) (hd : ∀ ω, smooth (g ω)) (i : ℕ) (z : ℂ) :
    Measurable fun ω => iteratedFDeriv ℝ i (g ω) z := by
  induction i generalizing z with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ ℂ ℝ).symm.continuous.measurable.comp (hg z)
  | succ i ih =>
    simp only [Nat.succ_eq_add_one, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have hi : ((i : ℕ) : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast ENat.natCast_lt_top i
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => ℂ) ℝ).symm.continuous.measurable.comp
      (measurable_fderiv_at_point ih (fun ω => (hd ω).differentiable_iteratedFDeriv hi) z)

/-- A distribution can be evaluated measurably against a family of compactly supported tests
once their pointwise values are Borel. -/
theorem measurable_pairing_of_testValues {Ω : Type} [MeasurableSpace Ω] {U : Window}
    {K : Compacts ℂ} (hK : (K : Set ℂ) ⊆ U) (φ : Ω → 𝓓^{⊤}_{K}(ℂ, ℝ))
    (h : ∀ z, Measurable fun ω => φ ω z) :
    Measurable fun p : Fld U × Ω => p.1 (TestFunction.ofSupportedIn hK (φ p.2)) :=
  measurable_pairing_of_testJets hK φ fun i z =>
    measurable_testJets_of_eval h (fun ω => (φ ω).contDiff) i z

end IGBlueprint.Lib.N29_2
