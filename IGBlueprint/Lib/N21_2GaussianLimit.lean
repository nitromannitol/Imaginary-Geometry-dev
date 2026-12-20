import IGBlueprint.Lib.N21_2ConditionalGaussianAll
import IGBlueprint.Lib.N21_2GaussianMean
import Mathlib.Topology.MetricSpace.Sequences

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- Almost-sure limits of scalar Gaussian variables remain Gaussian
when their variances converge to a finite value. -/
theorem gaussian_limit_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ→Ω→ℝ} {g : Ω→ℝ} (hf : ∀ n,Measurable (f n)) (hg : Measurable g)
    {m : ℕ→ℝ} {v : ℕ→ℝ} {b : ℝ} (hv : ∀ n,0≤v n) (hb : 0≤b)
    (hG : ∀ n,P.map (f n)=gaussianReal (m n) (v n).toNNReal)
    (hV : Tendsto v atTop (𝓝 b)) (hL : ∀ᵐ x∂P,Tendsto (fun n=>f n x) atTop (𝓝 (g x))) :
    ∃ a : ℝ,P.map g=gaussianReal a b.toNNReal := by
  let S (k : ℕ) : Set Ω := {x|∀ n,|f n x|≤(k:ℝ)}
  have hSmono : Monotone S := fun i j hij x hx n=>(hx n).trans (by exact_mod_cast hij)
  have hSunion : ∀ᵐ x∂P,x∈⋃ k,S k := by
    filter_upwards [hL] with x hx
    obtain ⟨c,hc⟩ := (isBounded_range_of_tendsto _ hx).subset_closedBall 0
    obtain ⟨k,hk⟩ := exists_nat_gt c
    exact mem_iUnion.2 ⟨k,fun n=>((mem_closedBall_zero_iff.1 (hc (mem_range_self n))).trans hk.le)⟩
  have hSup : ⨆ k, P (S k)=1 := by
    rw [← hSmono.measure_iUnion,measure_congr (show (⋃ k,S k)=ᵐ[P] univ from hSunion.mono fun x hx=>by simp [hx]),measure_univ]
  obtain ⟨k,hk⟩ : ∃ k,(1/2:ℝ≥0∞)<P (S k) := by
    by_contra! h
    have he := iSup_le h
    rw [hSup] at he
    norm_num at he
  have hm (n : ℕ) : |m n|≤(k:ℝ) := by
    by_contra! h
    have hsub : S k⊆(f n) ⁻¹' {x| |x|≤(k:ℝ)} := fun x hx=>hx n
    have hle := measure_mono (μ:=P) hsub
    rw [← Measure.map_apply (hf n) (show MeasurableSet {x : ℝ| |x|≤(k:ℝ)} from measurableSet_le measurable_id.abs measurable_const),hG n] at hle
    exact not_lt_of_ge (hle.trans (gaussian_abs_interval_le_half h)) hk
  obtain ⟨a,ha,ψ,hψ,hma⟩ := tendsto_subseq_of_bounded (isBounded_closedBall (x:=(0:ℝ)) (r:=(k:ℝ)))
    (fun n=>mem_closedBall_zero_iff.2 (hm n))
  refine ⟨a,?_⟩
  apply gaussian_of_rational_chars hg _ _ hb
  intro q
  have hC : Tendsto (fun n=>∫ x,cis ((q:ℝ)*f (ψ n) x)∂P) atTop
      (𝓝 (∫ x,cis ((q:ℝ)*g x)∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _=>1)
      (fun n=>(continuous_cis.measurable.comp ((hf (ψ n)).const_mul _)).aestronglyMeasurable)
      (integrable_const _) (fun n=>ae_of_all _ fun _=>(norm_cis _).le) ?_
    filter_upwards [hL] with x hx
    exact (continuous_cis.tendsto _).comp ((hx.comp hψ.tendsto_atTop).const_mul _)
  have he (n : ℕ) : (∫ x,cis ((q:ℝ)*f (ψ n) x)∂P)=
      charGaussian ((q:ℝ)*m (ψ n)) ((q:ℝ)^2*v (ψ n)) := by
    rw [← integral_map (hf (ψ n)).aemeasurable
      (show AEStronglyMeasurable (fun y : ℝ=>cis ((q:ℝ)*y)) (P.map (f (ψ n))) from (continuous_cis.comp (continuous_const.mul continuous_id)).aestronglyMeasurable),hG]
    have hh := charFun_gaussianReal (μ:=m (ψ n)) (v:=(v (ψ n)).toNNReal) (q:ℝ)
    rw [charFun_apply_real] at hh
    simp_rw [← Complex.ofReal_mul] at hh
    change (∫ y,cis ((q:ℝ)*y)∂gaussianReal (m (ψ n)) (v (ψ n)).toNNReal)=_ at hh
    rw [Real.coe_toNNReal _ (hv _)] at hh
    rw [hh,charGaussian]
    congr 1
    push_cast
    ring
  have hT : Continuous (fun z : ℝ×ℝ=>charGaussian z.1 z.2) := by unfold charGaussian;fun_prop
  have hR := (hT.tendsto _).comp ((hma.const_mul (q:ℝ)).prodMk_nhds ((hV.comp hψ.tendsto_atTop).const_mul ((q:ℝ)^2)))
  exact tendsto_nhds_unique hC (hR.congr fun n=>(he n).symm)

end IGBlueprint.Lib.N21_2
