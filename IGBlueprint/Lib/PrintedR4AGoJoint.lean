import LQGMetric.Statement.Field
import LQGMetric.Field.Measurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Kernel.CondDistrib

/-!
The joint law of a random distribution and a state, from the conditional characteristic functions
given the state. The test functions for which the conditional characteristic function is known may
depend on the state, as long as the given test function is a limit of them.
-/

open MeasureTheory ProbabilityTheory Filter Set Complex LQGMetric
open scoped Topology ENNReal Distributions

noncomputable section

namespace IGBlueprint.PrintedIV.R4A

variable {U : TopologicalSpace.Opens ℂ}

/-- A finite measure on distributions is determined by its characteristic functional. -/
theorem distOn_measure_ext (m1 m2 : Measure (DistOn U)) [IsFiniteMeasure m1] [IsFiniteMeasure m2]
    (h : ∀ φ : TestOn U, ∫ x, cexp (I * (x φ : ℂ)) ∂m1 = ∫ x, cexp (I * (x φ : ℂ)) ∂m2) :
    m1 = m2 := by
  classical
  set e : DistOn U → (TestOn U → ℝ) := fun x φ => x φ with he
  have hem : Measurable e := comap_measurable e
  have key : m1.map e = m2.map e := by
    have hfin : ∀ J : Finset (TestOn U), (m1.map e).map J.restrict = (m2.map e).map J.restrict := by
      intro J
      have hJ : Measurable (J.restrict : (TestOn U → ℝ) → (J → ℝ)) := Finset.measurable_restrict J
      refine Measure.ext_of_charFunDual ?_
      funext L
      set c : TestOn U := ∑ j : J, L (Pi.single j 1) • (j : TestOn U) with hc
      have hL : ∀ x : DistOn U, L (J.restrict (e x)) = x c := by
        intro x
        have e1 : J.restrict (e x)
            = ∑ j : J, (x (j : TestOn U)) • (Pi.single j (1 : ℝ) : J → ℝ) := by
          funext i
          simp [he, Finset.sum_apply, Pi.single_apply]
        rw [e1, hc, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      have hm : ∀ m : Measure (DistOn U), charFunDual ((m.map e).map J.restrict) L
          = ∫ x, cexp (I * (x c : ℂ)) ∂m := by
        intro m
        rw [charFunDual_apply, Measure.map_map hJ hem,
          integral_map (hJ.comp hem).aemeasurable (by fun_prop)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [Function.comp_apply, hL]
        rw [mul_comm]
      rw [hm, hm, h]
    have h1 : IsProjectiveLimit (m1.map e) fun J : Finset (TestOn U) => (m2.map e).map J.restrict :=
      fun J => hfin J
    have h2 : IsProjectiveLimit (m2.map e) fun J : Finset (TestOn U) => (m2.map e).map J.restrict :=
      fun J => rfl
    exact h1.unique h2
  ext s hs
  obtain ⟨t, ht, rfl⟩ := hs
  have h1 := congrArg (fun m : Measure (TestOn U → ℝ) => m t) key
  simpa only [Measure.map_apply hem ht] using h1

/-- A function of a state and a test function which takes countably many test functions is
measurable. -/
theorem measurable_comp_countable {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace E] {Φ : D → TestOn U} (hc : (range Φ).Countable)
    (hf : ∀ ψ, MeasurableSet (Φ ⁻¹' {ψ})) {S : Ω → D} (hS : Measurable S)
    {g : TestOn U → Ω → E} (hg : ∀ ψ, Measurable (g ψ)) :
    Measurable fun ω => g (Φ (S ω)) ω := by
  have : Countable (range Φ) := hc.to_subtype
  let _ : MeasurableSpace (range Φ) := ⊤
  have h1 : Measurable fun q : range Φ × Ω => g q.1 q.2 :=
    measurable_from_prod_countable_right fun r => hg r
  have h2 : Measurable fun ω => (⟨Φ (S ω), mem_range_self _⟩ : range Φ) := by
    refine measurable_to_countable' fun r => ?_
    have e : (fun ω => (⟨Φ (S ω), mem_range_self _⟩ : range Φ)) ⁻¹' {r}
        = S ⁻¹' (Φ ⁻¹' {(r : TestOn U)}) := by
      ext ω
      simp [Subtype.ext_iff]
    rw [e]
    exact hS (hf _)
  exact h1.comp (h2.prodMk measurable_id)

variable {D : Type*} [MeasurableSpace D]

theorem norm_cexp_I (a : ℝ) : ‖cexp (I * (a : ℂ))‖ = 1 := by
  rw [mul_comm, norm_exp_ofReal_mul_I]

/-- The identity for a test function which depends on the state. -/
theorem setIntegral_cexp_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {h : Ω → DistOn U} (hh : ∀ ψ, Measurable fun ω => h ω ψ) {S : Ω → D} (hS : Measurable S)
    {Good : TestOn U → D → Prop} {K : TestOn U → D → ℂ} (hKm : ∀ ψ, Measurable (K ψ))
    (hK1 : ∀ ψ s, ‖K ψ s‖ ≤ 1)
    (hk : ∀ ψ G, MeasurableSet G → (∀ s ∈ G, Good ψ s) →
      ∫ ω in S ⁻¹' G, cexp (I * (h ω ψ : ℂ)) ∂μ = ∫ ω in S ⁻¹' G, K ψ (S ω) ∂μ)
    {Φ : D → TestOn U} (hc : (range Φ).Countable) (hf : ∀ ψ, MeasurableSet (Φ ⁻¹' {ψ}))
    (hG : ∀ s, Good (Φ s) s) {A : Set D} (hA : MeasurableSet A) :
    ∫ ω in S ⁻¹' A, cexp (I * (h ω (Φ (S ω)) : ℂ)) ∂μ
      = ∫ ω in S ⁻¹' A, K (Φ (S ω)) (S ω) ∂μ := by
  have : Countable (range Φ) := hc.to_subtype
  set G : range Φ → Set D := fun r => A ∩ Φ ⁻¹' {(r : TestOn U)} with hGdef
  have hGm : ∀ r, MeasurableSet (S ⁻¹' G r) := fun r => hS (hA.inter (hf _))
  have hdis : Pairwise (Function.onFun Disjoint fun r => S ⁻¹' G r) := by
    intro r r' hrr
    refine Set.disjoint_left.2 fun ω h1 h2 => hrr (Subtype.ext ?_)
    exact (show Φ (S ω) = r from h1.2).symm.trans h2.2
  have hU : S ⁻¹' A = ⋃ r, S ⁻¹' G r := by
    ext ω
    simp only [mem_iUnion, mem_preimage, hGdef, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨⟨Φ (S ω), mem_range_self _⟩, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  have m1 : Measurable fun ω => cexp (I * (h ω (Φ (S ω)) : ℂ)) :=
    measurable_comp_countable hc hf hS (g := fun ψ ω => cexp (I * (h ω ψ : ℂ)))
      fun ψ => by have := hh ψ; fun_prop
  have m2 : Measurable fun ω => K (Φ (S ω)) (S ω) :=
    measurable_comp_countable hc hf hS (g := fun ψ ω => K ψ (S ω)) fun ψ => (hKm ψ).comp hS
  have i1 : Integrable (fun ω => cexp (I * (h ω (Φ (S ω)) : ℂ))) μ :=
    Integrable.of_bound m1.aestronglyMeasurable 1 (ae_of_all _ fun ω => (norm_cexp_I _).le)
  have i2 : Integrable (fun ω => K (Φ (S ω)) (S ω)) μ :=
    Integrable.of_bound m2.aestronglyMeasurable 1 (ae_of_all _ fun ω => hK1 _ _)
  rw [hU, integral_iUnion hGm hdis i1.integrableOn, integral_iUnion hGm hdis i2.integrableOn]
  refine tsum_congr fun r => ?_
  have e : ∀ ω ∈ S ⁻¹' G r, Φ (S ω) = r := fun ω hω => hω.2
  rw [setIntegral_congr_fun (hGm r) (g := fun ω => cexp (I * (h ω r : ℂ)))
      fun ω hω => by simp only [e ω hω],
    setIntegral_congr_fun (hGm r) (f := fun ω => K (Φ (S ω)) (S ω)) (g := fun ω => K r (S ω))
      fun ω hω => by simp only [e ω hω]]
  refine hk r (G r) (hA.inter (hf _)) fun s hs => ?_
  have hs' : Φ s = r := hs.2
  exact hs' ▸ hG s

/-- **The joint law.** Two random distributions with states, such that the law of the first state is
absolutely continuous with respect to that of the second and the two have the same conditional
characteristic functions given the state. Then the joint laws are absolutely continuous. -/
theorem map_pair_absolutelyContinuous_of_kernel {Ω1 Ω2 : Type*} [MeasurableSpace Ω1]
    [MeasurableSpace Ω2] {μ1 : Measure Ω1} {μ2 : Measure Ω2} [IsProbabilityMeasure μ1]
    [IsProbabilityMeasure μ2] {h1 : Ω1 → DistOn U} {h2 : Ω2 → DistOn U}
    (hh1 : ∀ ψ, Measurable fun ω => h1 ω ψ) (hh2 : ∀ ψ, Measurable fun ω => h2 ω ψ)
    {S1 : Ω1 → D} {S2 : Ω2 → D} (hS1 : Measurable S1) (hS2 : Measurable S2)
    (hac : μ1.map S1 ≪ μ2.map S2)
    {Good : TestOn U → D → Prop} {K : TestOn U → D → ℂ} (hKm : ∀ ψ, Measurable (K ψ))
    (hK1 : ∀ ψ s, ‖K ψ s‖ ≤ 1)
    (hk1 : ∀ ψ G, MeasurableSet G → (∀ s ∈ G, Good ψ s) →
      ∫ ω in S1 ⁻¹' G, cexp (I * (h1 ω ψ : ℂ)) ∂μ1 = ∫ ω in S1 ⁻¹' G, K ψ (S1 ω) ∂μ1)
    (hk2 : ∀ ψ G, MeasurableSet G → (∀ s ∈ G, Good ψ s) →
      ∫ ω in S2 ⁻¹' G, cexp (I * (h2 ω ψ : ℂ)) ∂μ2 = ∫ ω in S2 ⁻¹' G, K ψ (S2 ω) ∂μ2)
    (hcut : ∀ φ : TestOn U, ∃ Φ : ℕ → D → TestOn U,
      (∀ n, (range (Φ n)).Countable) ∧ (∀ n ψ, MeasurableSet (Φ n ⁻¹' {ψ})) ∧
      (∀ n s, Good (Φ n s) s) ∧
      (∀ᵐ ω ∂μ1, Tendsto (fun n => h1 ω (Φ n (S1 ω))) atTop (𝓝 (h1 ω φ))) ∧
      (∀ᵐ ω ∂μ2, Tendsto (fun n => h2 ω (Φ n (S2 ω))) atTop (𝓝 (h2 ω φ)))) :
    μ1.map (fun ω => (h1 ω, S1 ω)) ≪ μ2.map (fun ω => (h2 ω, S2 ω)) := by
  have hm1 : Measurable h1 := measurable_distOn_iff.2 hh1
  have hm2 : Measurable h2 := measurable_distOn_iff.2 hh2
  set ρ := (μ1.map S1).rnDeriv (μ2.map S2) with hρ
  have hρm : Measurable ρ := Measure.measurable_rnDeriv _ _
  have : IsProbabilityMeasure (μ1.map S1) :=
    ⟨by rw [Measure.map_apply hS1 MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μ2.map S2) :=
    ⟨by rw [Measure.map_apply hS2 MeasurableSet.univ, preimage_univ, measure_univ]⟩
  set ν := μ2.withDensity fun ω => ρ (S2 ω) with hν
  have hρS : Measurable fun ω => ρ (S2 ω) := hρm.comp hS2
  have hνmap : ν.map S2 = μ1.map S1 := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ hac, ← hρ]
    ext A hA
    rw [Measure.map_apply hS2 hA, hν, withDensity_apply _ (hS2 hA), withDensity_apply _ hA,
      setLIntegral_map hA hρm hS2]
  have : IsProbabilityMeasure ν := by
    constructor
    have h := congrArg (fun m : Measure D => m univ) hνmap
    simp only [Measure.map_apply hS2 MeasurableSet.univ,
      Measure.map_apply hS1 MeasurableSet.univ, preimage_univ, measure_univ] at h
    exact h
  have hνμ : ν ≪ μ2 := withDensity_absolutelyContinuous _ _
  have hρlt : ∀ᵐ ω ∂μ2, ρ (S2 ω) < ∞ :=
    ae_of_ae_map hS2.aemeasurable (Measure.rnDeriv_lt_top (μ1.map S1) (μ2.map S2))
  have hρi : Integrable (fun ω => (ρ (S2 ω)).toReal) μ2 :=
    (integrable_map_measure (hρm.ennreal_toReal.aestronglyMeasurable)
      hS2.aemeasurable).1 (integrable_toReal_of_lintegral_ne_top hρm.aemeasurable
      (Measure.lintegral_rnDeriv_lt_top (μ1.map S1) (μ2.map S2)).ne)
  -- the characteristic functionals agree on every set of states
  have main : ∀ (φ : TestOn U) (A : Set D), MeasurableSet A →
      ∫ ω in S1 ⁻¹' A, cexp (I * (h1 ω φ : ℂ)) ∂μ1
        = ∫ ω in S2 ⁻¹' A, cexp (I * (h2 ω φ : ℂ)) ∂ν := by
    intro φ A hA
    obtain ⟨Φ, hc, hf, hG, ha1, ha2⟩ := hcut φ
    have me1 : ∀ n, Measurable fun ω => cexp (I * (h1 ω (Φ n (S1 ω)) : ℂ)) := fun n =>
      measurable_comp_countable (hc n) (hf n) hS1 (g := fun ψ ω => cexp (I * (h1 ω ψ : ℂ)))
        fun ψ => by have := hh1 ψ; fun_prop
    have me2 : ∀ n, Measurable fun ω => cexp (I * (h2 ω (Φ n (S2 ω)) : ℂ)) := fun n =>
      measurable_comp_countable (hc n) (hf n) hS2 (g := fun ψ ω => cexp (I * (h2 ω ψ : ℂ)))
        fun ψ => by have := hh2 ψ; fun_prop
    have mk : ∀ n, Measurable fun s => K (Φ n s) s := fun n =>
      measurable_comp_countable (hc n) (hf n) measurable_id (g := K) hKm
    have step : ∀ n, ∫ ω in S1 ⁻¹' A, cexp (I * (h1 ω (Φ n (S1 ω)) : ℂ)) ∂μ1
        = ∫ ω in S2 ⁻¹' A, cexp (I * (h2 ω (Φ n (S2 ω)) : ℂ)) ∂ν := by
      intro n
      set k : D → ℂ := fun s => K (Φ n s) s with hkdef
      set e : Ω2 → ℂ := fun ω => cexp (I * (h2 ω (Φ n (S2 ω)) : ℂ)) with hedef
      have ei : Integrable e μ2 :=
        Integrable.of_bound (me2 n).aestronglyMeasurable 1 (ae_of_all _ fun ω => (norm_cexp_I _).le)
      have ki : Integrable (fun ω => k (S2 ω)) μ2 :=
        Integrable.of_bound ((mk n).comp hS2).aestronglyMeasurable 1
          (ae_of_all _ fun ω => hK1 _ _)
      have hm : MeasurableSpace.comap S2 inferInstance ≤ ‹MeasurableSpace Ω2› := hS2.comap_le
      have hS2m : Measurable[MeasurableSpace.comap S2 inferInstance] S2 := comap_measurable S2
      have hce : (fun ω => k (S2 ω)) =ᵐ[μ2] μ2[e|MeasurableSpace.comap S2 inferInstance] := by
        refine ae_eq_condExp_of_forall_setIntegral_eq hm ei (fun _ _ _ => Integrable.integrableOn ki)
          (fun t ht _ => ?_)
          (((mk n).comp hS2m).stronglyMeasurable.aestronglyMeasurable)
        obtain ⟨B, hB, rfl⟩ := ht
        exact (setIntegral_cexp_comp hh2 hS2 hKm hK1 hk2 (hc n) (hf n) (hG n) hB).symm
      set r : Ω2 → ℝ := fun ω => A.indicator (fun _ => (1 : ℝ)) (S2 ω) * (ρ (S2 ω)).toReal with hr
      have hrm : StronglyMeasurable[MeasurableSpace.comap S2 inferInstance] r :=
        (((measurable_const.indicator hA).comp hS2m).mul
          (hρm.ennreal_toReal.comp hS2m)).stronglyMeasurable
      have hrb : ∀ ω, ‖r ω‖ ≤ (ρ (S2 ω)).toReal := by
        intro ω
        rw [hr, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ENNReal.toReal_nonneg)]
        refine mul_le_of_le_one_left ENNReal.toReal_nonneg ?_
        by_cases h : S2 ω ∈ A <;> simp [h]
      have hrei : Integrable (r • e) μ2 := by
        refine hρi.mono' ((hrm.mono hm).aestronglyMeasurable.smul ei.aestronglyMeasurable)
          (ae_of_all _ fun ω => ?_)
        rw [Pi.smul_apply', norm_smul, hedef, norm_cexp_I, mul_one]
        exact hrb ω
      have hpull : μ2[r • e|MeasurableSpace.comap S2 inferInstance]
          =ᵐ[μ2] r • μ2[e|MeasurableSpace.comap S2 inferInstance] :=
        condExp_smul_of_aestronglyMeasurable_left hrm.aestronglyMeasurable hrei ei
      have e1 : ∫ ω, r ω • e ω ∂μ2 = ∫ ω, r ω • k (S2 ω) ∂μ2 := by
        have h1 : ∫ ω, (μ2[r • e|MeasurableSpace.comap S2 inferInstance]) ω ∂μ2
            = ∫ ω, (r • e) ω ∂μ2 := integral_condExp hm
        refine h1.symm.trans (integral_congr_ae ?_)
        filter_upwards [hpull, hce] with ω h2 h3
        rw [h2, Pi.smul_apply', ← h3]
      have eν : ∀ f : Ω2 → ℂ, ∫ ω in S2 ⁻¹' A, f ω ∂ν = ∫ ω, r ω • f ω ∂μ2 := by
        intro f
        rw [hν, restrict_withDensity (hS2 hA), integral_withDensity_eq_integral_toReal_smul hρS
          (ae_restrict_of_ae hρlt), ← integral_indicator (hS2 hA)]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        by_cases h : S2 ω ∈ A
        · rw [indicator_of_mem (show ω ∈ S2 ⁻¹' A from h), hr]
          simp [h]
        · rw [indicator_of_notMem (show ω ∉ S2 ⁻¹' A from h), hr]
          simp [h]
      rw [setIntegral_cexp_comp hh1 hS1 hKm hK1 hk1 (hc n) (hf n) (hG n) hA]
      have t1 : ∫ ω in S1 ⁻¹' A, k (S1 ω) ∂μ1 = ∫ ω in S2 ⁻¹' A, k (S2 ω) ∂ν := by
        rw [← setIntegral_map hA (mk n).aestronglyMeasurable hS1.aemeasurable,
          ← setIntegral_map hA (mk n).aestronglyMeasurable hS2.aemeasurable, hνmap]
      refine t1.trans ?_
      rw [eν, eν]
      exact e1.symm
    have l1 : Tendsto (fun n => ∫ ω in S1 ⁻¹' A, cexp (I * (h1 ω (Φ n (S1 ω)) : ℂ)) ∂μ1) atTop
        (𝓝 (∫ ω in S1 ⁻¹' A, cexp (I * (h1 ω φ : ℂ)) ∂μ1)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (me1 n).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun ω => (norm_cexp_I _).le) ?_
      filter_upwards [ae_restrict_of_ae ha1] with ω h
      exact ((Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal)).tendsto _).comp h
    have l2 : Tendsto (fun n => ∫ ω in S2 ⁻¹' A, cexp (I * (h2 ω (Φ n (S2 ω)) : ℂ)) ∂ν) atTop
        (𝓝 (∫ ω in S2 ⁻¹' A, cexp (I * (h2 ω φ : ℂ)) ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (me2 n).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun ω => (norm_cexp_I _).le) ?_
      filter_upwards [ae_restrict_of_ae (hνμ.ae_le ha2)] with ω h
      exact ((Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal)).tendsto _).comp h
    exact tendsto_nhds_unique l1 (l2.congr fun n => (step n).symm)
  have key : μ1.map (fun ω => (h1 ω, S1 ω)) = ν.map (fun ω => (h2 ω, S2 ω)) := by
    refine Measure.ext_prod fun {B A} hB hA => ?_
    have hr : (μ1.restrict (S1 ⁻¹' A)).map h1 = (ν.restrict (S2 ⁻¹' A)).map h2 := by
      refine distOn_measure_ext _ _ fun φ => ?_
      have he : AEStronglyMeasurable (fun x : DistOn U => cexp (I * (x φ : ℂ)))
          ((μ1.restrict (S1 ⁻¹' A)).map h1) ∧
          AEStronglyMeasurable (fun x : DistOn U => cexp (I * (x φ : ℂ)))
          ((ν.restrict (S2 ⁻¹' A)).map h2) := by
        have h : Measurable fun x : DistOn U => x φ := measurable_distOn_iff.1 measurable_id φ
        have h' : Measurable fun x : DistOn U => cexp (I * (x φ : ℂ)) :=
          Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.measurable_ofReal.comp h))
        exact ⟨h'.aestronglyMeasurable, h'.aestronglyMeasurable⟩
      rw [integral_map hm1.aemeasurable he.1, integral_map hm2.aemeasurable he.2]
      exact main φ A hA
    have h := congrArg (fun m : Measure (DistOn U) => m B) hr
    simp only [Measure.map_apply hm1 hB, Measure.map_apply hm2 hB,
      Measure.restrict_apply (hm1 hB), Measure.restrict_apply (hm2 hB)] at h
    rw [Measure.map_apply (hm1.prodMk hS1) (hB.prod hA),
      Measure.map_apply (hm2.prodMk hS2) (hB.prod hA), mk_preimage_prod, mk_preimage_prod]
    exact h
  rw [key]
  exact hνμ.map (hm2.prodMk hS2)

end IGBlueprint.PrintedIV.R4A
