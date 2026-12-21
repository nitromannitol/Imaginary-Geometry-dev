import IGBlueprint.Fields
import IGBlueprint.Lib.N21_2
import LQGMetric.Field.StandardBorelRange
import InteractingSLE.GFF.LocalSets.IndepCharFun

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib.N21_2 LQGMetric

/-- Integer combinations of the existing countable field generators are
dense in the test-function topology on any window. -/
theorem exists_comb_tendsto {U : Window} (φ : Test U) :
    ∃ c : ℕ→CoordJ,Tendsto (fun k=>comb U (c k)) atTop (𝓝 φ) := by
  obtain ⟨n,hn⟩ := exists_exhaustK_superset U φ.hasCompactSupport.isCompact φ.tsupport_subset
  let ψ := mkT U φ hn
  have hψφ : iotaK U n ψ=φ := by ext; rfl
  obtain ⟨s,hs,hlim⟩ := mem_closure_iff_seq_limit.1 (show ψ∈closure (combSub U n : Set _) by
    rw [(dense_combSub U n).closure_eq];trivial)
  choose c hc using hs
  refine ⟨c,?_⟩
  simp_rw [hc]
  rw [←hψφ]
  exact ((iotaK U n).continuous.tendsto ψ).comp hlim

theorem fld_measure_eq_of_char {U : Window} {ν μ : Measure (Fld U)} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (h : ∀ φ : Test U,(∫ T,cis (T φ)∂ν)=∫ T,cis (T φ)∂μ) : ν=μ := by
  have hgen : (inferInstance : MeasurableSpace (Fld U)) = MeasurableSpace.generateFrom
      {s | ∃ t∈measurableCylinders (fun _ : Test U=>ℝ),(fun (T : Fld U) (φ : Test U)=>T φ) ⁻¹' t=s} := by
    change MeasurableSpace.comap (fun (T : Fld U) (φ : Test U)=>T φ) MeasurableSpace.pi=_
    rw [←generateFrom_measurableCylinders,MeasurableSpace.comap_generateFrom]
    rfl
  refine ext_of_generate_finite _ hgen (isPiSystem_measurableCylinders.comap _) ?_ ?_
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨I,S,hS,rfl⟩ := (mem_measurableCylinders t).1 ht
    let proj (T : Fld U) (i : I) : ℝ := T i
    have hp : Measurable proj := measurable_pi_iff.2 fun i=>measurable_distOn_apply (i : Test U)
    have hdual (L : StrongDual ℝ (I→ℝ)) (T : Fld U) :
        L (proj T)=T (∑ i : I,L (fun j=>if i=j then 1 else 0) • (i : Test U)) := by
      have hL := LinearMap.pi_apply_eq_sum_univ (L : (I→ℝ)→ₗ[ℝ]ℝ) (proj T)
      simp only [ContinuousLinearMap.coe_coe] at hL
      rw [hL,map_sum]
      refine Finset.sum_congr rfl fun i _=>?_ 
      rw [map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
    have hproj : ν.map proj=μ.map proj := by
      refine Measure.ext_of_charFunDual (funext fun L=>?_)
      rw [charFunDual_apply,charFunDual_apply,integral_map hp.aemeasurable (by fun_prop),integral_map hp.aemeasurable (by fun_prop)]
      simp_rw [hdual,mul_comm _ Complex.I]
      simpa [cis,mul_comm] using h (∑ i : I,L (fun j=>if i=j then 1 else 0) • (i : Test U))
    have e : ν.map proj S=μ.map proj S := by rw [hproj]
    rw [Measure.map_apply hp hS,Measure.map_apply hp hS] at e
    exact e
  · have e := h 0
    simp only [map_zero,cis,Complex.ofReal_zero,zero_mul,Complex.exp_zero,integral_const,Complex.real_smul,mul_one] at e
    have e' : ν.real univ=μ.real univ := by exact_mod_cast e
    rw [measureReal_def,measureReal_def] at e'
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e'

/-- Countably many characteristic-function tests suffice for the entire
finite distribution law. -/
theorem fld_measure_eq_of_comb_char {U : Window} {ν μ : Measure (Fld U)} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (h : ∀ c : CoordJ,(∫ T,cis (T (comb U c))∂ν)=∫ T,cis (T (comb U c))∂μ) : ν=μ := by
  apply fld_measure_eq_of_char
  intro φ
  obtain ⟨c,hc⟩ := exists_comb_tendsto φ
  have hlim (P : Measure (Fld U)) [IsFiniteMeasure P] :
      Tendsto (fun n=>∫ T,cis (T (comb U (c n)))∂P) atTop (𝓝 (∫ T,cis (T φ)∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _=>1) (fun n=>?_ ) (integrable_const _)
      (fun n=>ae_of_all _ fun T=>?_ ) (ae_of_all _ fun T=>?_)
    · exact (continuous_cis.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable
    · unfold cis
      rw [Complex.norm_exp]
      simp
    · exact (continuous_cis.tendsto _).comp ((T.continuous.tendsto φ).comp hc)
  have hν := hlim ν
  simp_rw [h] at hν
  exact tendsto_nhds_unique hν (hlim μ)

end IGBlueprint.Lib.N22_1
