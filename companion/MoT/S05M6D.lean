import IGBlueprint.Lib.N4_1FieldLimit
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import MoT.S03F4A

/-!
# 5.M6, part D: continuity of the free characters in the test

Two functions of a test of mass zero which are continuous on the tests with support in a fixed compact set
are equal if they agree on one fixed countable family (`exists_family`). The character of any random field
and the character of the free field with a locally integrable mean are such functions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical Distributions

namespace MoT.S05M6

open MoT.S03F1 LQGMetric

variable {U : Window}

/-- The tests with support in the `n`-th compact set, as tests on `U`. -/
def inc (n : ℕ) (ψ : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ)) : Test U := TestFunction.ofSupportedIn (exhaustK_subset U n) ψ

theorem inc_apply (n : ℕ) (ψ : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ)) (z : ℂ) : inc n ψ z = ψ z := rfl

theorem continuous_inc (n : ℕ) : Continuous (inc (U := U) n) :=
  TestFunction.continuous_ofSupportedIn (exhaustK_subset U n)

/-- One countable family of tests of mass zero decides. -/
theorem exists_family (U : Window) : ∃ e : ℕ × ℕ → Test U, (∀ i, ∫ z, e i z = 0) ∧
    ∀ A B : Test U → ℂ, (∀ n, Continuous fun ψ => A (inc n ψ)) → (∀ n, Continuous fun ψ => B (inc n ψ)) →
      (∀ i, A (e i) = B (e i)) → ∀ φ : Test U, ∫ z, φ z = 0 → A φ = B φ := by
  let Z : ℕ → Type := fun n => {ψ : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) // ∫ z, ψ z = 0}
  have hZ : ∀ n, Nonempty (Z n) := fun n => ⟨⟨0, by simp⟩⟩
  have hS : ∀ n, TopologicalSpace.SeparableSpace (Z n) := fun n => by
    have h1 : SecondCountableTopology 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) := secondCountableTopology_testK _
    have h2 : SecondCountableTopology (Z n) := TopologicalSpace.Subtype.secondCountableTopology _
    infer_instance
  let d : ∀ n, ℕ → Z n := fun n => TopologicalSpace.denseSeq (Z n)
  refine ⟨fun i => inc i.1 (d i.1 i.2).1, fun i => (d i.1 i.2).2, fun A B hA hB h φ hφ => ?_⟩
  obtain ⟨n, hn⟩ := exists_exhaustK_superset U φ.hasCompactSupport.isCompact φ.tsupport_subset
  have h1 : (fun ψ : Z n => A (inc n ψ.1)) = fun ψ : Z n => B (inc n ψ.1) :=
    (TopologicalSpace.denseRange_denseSeq (Z n)).equalizer ((hA n).comp continuous_subtype_val)
      ((hB n).comp continuous_subtype_val) (funext fun k => h (n, k))
  have h2 : inc n (mkT U φ hn) = φ := by ext z; rfl
  have h3 := congrFun h1 ⟨mkT U φ hn, hφ⟩
  simpa only [h2] using h3

/-- The character of a law on fields is continuous in the test. -/
theorem continuous_char (ν : Measure (Fld U)) [IsProbabilityMeasure ν] (n : ℕ) :
    Continuous fun ψ => ∫ y, cis (y (inc n ψ)) ∂ν := by
  refine continuous_of_dominated (bound := fun _ => 1) (fun ψ => ?_) (fun ψ => ?_) (integrable_const _)
    (Eventually.of_forall fun y => continuous_cis.comp ((map_continuous y).comp (continuous_inc n)))
  · exact (continuous_cis.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable
  · exact Eventually.of_forall fun y => (norm_cis _).le

theorem continuous_mean {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U)) (n : ℕ) :
    Continuous fun ψ => ∫ z, m z * inc (U := U) n ψ z := by
  simp only [← S03F4.regular_eval hm]
  exact (map_continuous (regular U m)).comp (continuous_inc n)

theorem continuous_pair {K : ℂ → ℂ → ℝ} (hK : Ker U K) (n : ℕ) :
    Continuous fun ψ => pair K (inc (U := U) n ψ) (inc n ψ) := by
  obtain ⟨χ, h01, h1⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (exhaustK U n).isCompact (exhaustK_subset U n)
  let S : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) →L[ℝ] BoundedContinuousFunction ℂ (ℂ [×0]→L[ℝ] ℝ) :=
    ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ 0
  have hS : ∀ ψ z, S ψ z = iteratedFDeriv ℝ 0 ψ z := fun ψ z =>
    congrFun (ContDiffMapSupportedIn.structureMapCLM_top_apply ℝ ψ) z
  let N : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) → ℝ := fun ψ => dist (S ψ) 0
  have hN : Continuous N := by
    have h : Continuous fun ψ => S ψ := S.continuous
    exact h.dist continuous_const
  have hb : ∀ ψ z, |ψ z| ≤ N ψ := fun ψ z => by
    have h := BoundedContinuousFunction.dist_coe_le_dist (f := S ψ) (g := 0) z
    rwa [hS, BoundedContinuousFunction.coe_zero, Pi.zero_apply, dist_zero_right,
      norm_iteratedFDeriv_zero] at h
  have hbχ : ∀ ψ z, |ψ z| ≤ N ψ * χ z := fun ψ z => by
    by_cases hz : z ∈ (exhaustK U n : Set ℂ)
    · rw [h1 hz, Pi.one_apply, mul_one]; exact hb ψ z
    · rw [ψ.zero_on_compl hz]
      rw [Pi.zero_apply, abs_zero]; exact mul_nonneg dist_nonneg (h01 z).1
  have hev : ∀ z, Continuous fun ψ : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) => ψ z := fun z => by
    have e : (fun ψ : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) => ψ z) =
        fun ψ => (S ψ z) 0 := by
      funext ψ
      rw [hS, iteratedFDeriv_zero_apply]
    rw [e]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℂ) ℝ 0).continuous.comp
      ((continuous_eval_const z).comp S.continuous)
  simp only [pair_prod hK]
  refine continuous_iff_continuousAt.2 fun ψ₀ => ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p : ℂ × ℂ => (N ψ₀ + 1) ^ 2 * |K p.1 p.2 * χ p.1 * χ p.2|)
    (Eventually.of_forall fun ψ => (hK.int _ _).aestronglyMeasurable) ?_
    ((hK.int χ χ).abs.const_mul _) (Eventually.of_forall fun p => ?_)
  · filter_upwards [hN.continuousAt.eventually_lt continuousAt_const (lt_add_one (N ψ₀))] with ψ hψ
    refine Eventually.of_forall fun p => ?_
    have h2 : ∀ z, |ψ z| ≤ (N ψ₀ + 1) * |χ z| := fun z => by
      rw [abs_of_nonneg (h01 z).1]
      exact (hbχ ψ z).trans (mul_le_mul_of_nonneg_right hψ.le (h01 z).1)
    simp only [inc_apply, Real.norm_eq_abs, abs_mul]
    calc |K p.1 p.2| * |ψ p.1| * |ψ p.2|
        ≤ |K p.1 p.2| * ((N ψ₀ + 1) * |χ p.1|) * ((N ψ₀ + 1) * |χ p.2|) := by
          have := abs_nonneg (K p.1 p.2)
          have h3 := (abs_nonneg _).trans (h2 p.1)
          gcongr
          · exact h2 _
          · exact h2 _
      _ = _ := by ring
  · simp only [inc_apply]
    exact ((continuous_const.mul (hev p.1)).mul (hev p.2)).tendsto ψ₀

theorem continuous_charGaussian : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
  unfold charGaussian; fun_prop

end MoT.S05M6
