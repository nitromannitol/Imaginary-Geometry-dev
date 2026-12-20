import IGBlueprint.Lib.N21_2GaussianConvergence

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem exists_comb_tendsto_all {U : Window} (φ : Test U) :
    ∃ c : ℕ → CoordJ,Tendsto (fun n=>comb U (c n)) atTop (𝓝 φ) := by
  obtain ⟨n,hn⟩ := exists_exhaustK_superset U φ.hasCompactSupport.isCompact φ.tsupport_subset
  let ψ := mkT U φ hn
  have hψφ : iotaK U n ψ=φ := by ext; rfl
  obtain ⟨s,hs,hlim⟩ := mem_closure_iff_seq_limit.1 (show ψ∈closure (combSub U n : Set _) by
    rw [(dense_combSub U n).closure_eq];trivial)
  choose c hc using hs
  refine ⟨c,?_⟩
  simp_rw [hc]
  rw [← hψφ]
  exact ((iotaK U n).continuous.tendsto ψ).comp hlim

theorem gaussian_eval_integral {U : Window} {ν : Measure (Fld U)} {φ : Test U} {a : ℝ} {v : ℝ≥0}
    (h : ν.map (fun g=>g φ)=gaussianReal a v) :
    Integrable (fun g=>g φ) ν ∧ (∫ g,g φ∂ν)=a := by
  have hi := (memLp_id_gaussianReal (μ:=a) (v:=v) 1).integrable (by norm_num)
  rw [← h] at hi
  refine ⟨(integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable (measurable_distOn_apply φ).aemeasurable).1 hi,?_⟩
  change (∫ g,id (g φ)∂ν)=a
  rw [← integral_map (measurable_distOn_apply φ).aemeasurable stronglyMeasurable_id.aestronglyMeasurable,h]
  exact integral_id_gaussianReal

theorem gaussian_mean_tendsto_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ→Ω→ℝ} (hf : ∀ n,Measurable (f n)) {m : ℕ→ℝ} {v : ℕ→ℝ≥0}
    (hG : ∀ n,P.map (f n)=gaussianReal (m n) (v n))
    (hL : ∀ᵐ x∂P,Tendsto (fun n=>f n x) atTop (𝓝 0)) :
    Tendsto m atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero,Metric.tendsto_nhds]
  intro ε hε
  let S (k : ℕ) : Set Ω := {x|∀ n≥k,|f n x|≤ε/2}
  have hSmono : Monotone S := fun i j hij x hx n hn=>hx n (hij.trans hn)
  have hSunion : ∀ᵐ x∂P,x∈⋃ k,S k := by
    filter_upwards [hL] with x hx
    have h := (Metric.tendsto_nhds.1 hx) (ε/2) (by positivity)
    obtain ⟨k,hk⟩ := eventually_atTop.1 h
    exact mem_iUnion.2 ⟨k,fun n hn=>by simpa [Real.dist_eq] using (hk n hn).le⟩
  have hSup : ⨆ k,P (S k)=1 := by
    rw [← hSmono.measure_iUnion,measure_congr (show (⋃ k,S k)=ᵐ[P] univ from hSunion.mono fun x hx=>by simp [hx]),measure_univ]
  obtain ⟨k,hk⟩ : ∃ k,(1/2:ℝ≥0∞)<P (S k) := by
    by_contra! h
    have he := iSup_le h
    rw [hSup] at he
    norm_num at he
  apply eventually_atTop.2
  refine ⟨k,fun n hn=>?_⟩
  have hm : |m n|≤ε/2 := by
    by_contra! h
    have hsub : S k⊆(f n) ⁻¹' {x| |x|≤ε/2} := fun x hx=>hx n hn
    have hle := measure_mono (μ:=P) hsub
    rw [← Measure.map_apply (hf n) (show MeasurableSet {x : ℝ| |x|≤ε/2} from measurableSet_le measurable_id.abs measurable_const),hG n] at hle
    exact not_lt_of_ge (hle.trans (gaussian_abs_interval_le_half h)) hk
  rw [Real.dist_eq,sub_zero,Real.norm_eq_abs,abs_abs]
  linarith

def kernelMean {X : Type} [MeasurableSpace X] (U : Window) (K : Kernel X (Fld U)) (z : X) : Fld U :=
  pairJInv U (fun c=>∫ g,g (comb U c)∂K z)

theorem measurable_kernelMean {X : Type} [MeasurableSpace X] (U : Window) (K : Kernel X (Fld U)) :
    Measurable (kernelMean U K) :=
  (measurable_pairJInv U).comp (measurable_pi_iff.2 fun c=>((measurable_distOn_apply (comb U c)).stronglyMeasurable.integral_kernel (κ:=K)).measurable)

theorem kernelMean_coords {X : Type} [MeasurableSpace X] {U : Window} {K : Kernel X (Fld U)}
    [IsMarkovKernel K] {z : X} (h : ∀ c : CoordJ,∃ a v,(K z).map (fun g=>g (comb U c))=gaussianReal a v) :
    ∀ c : CoordJ,kernelMean U K z (comb U c)=∫ g,g (comb U c)∂K z := by
  obtain ⟨M,hM⟩ := gaussian_distribution_mean U (K z) h
  have he : (fun c=>∫ g,g (comb U c)∂K z)=pairJ U M := funext (fun c=>(hM c).symm)
  intro c
  rw [kernelMean,he,pairJInv_pairJ]
  exact hM c

theorem kernelMean_test {X : Type} [MeasurableSpace X] {U : Window} {K : Kernel X (Fld U)}
    [IsMarkovKernel K] {z : X} (h : ∀ c : CoordJ,∃ a v,(K z).map (fun g=>g (comb U c))=gaussianReal a v)
    (φ : Test U) {a : ℝ} {v : ℝ≥0} (hφ : (K z).map (fun g=>g φ)=gaussianReal a v)
    (c : ℕ → CoordJ) (hc : Tendsto (fun n=>comb U (c n)) atTop (𝓝 φ))
    (hD : ∀ n,∃ b w,(K z).map (fun g=>g (comb U (c n)-φ))=gaussianReal b w) :
    kernelMean U K z φ=a := by
  let ν := K z
  let M := kernelMean U K z
  choose b w hG using hD
  have hzero : Tendsto b atTop (𝓝 0) := gaussian_mean_tendsto_zero (fun n=>measurable_distOn_apply (comb U (c n)-φ)) hG
    (ae_of_all _ fun g=>by
      have hh := ((g.continuous.tendsto φ).comp hc).sub_const (g φ)
      have hh' : Tendsto (fun n=>g (comb U (c n))-g φ) atTop (𝓝 0) := by
        change Tendsto (fun n=>g (comb U (c n))-g φ) atTop (𝓝 (g φ-g φ)) at hh
        rw [sub_self] at hh
        exact hh
      exact hh'.congr (fun n=>(map_sub g (comb U (c n)) φ).symm))
  have he (n : ℕ) : b n=M (comb U (c n))-a := by
    obtain ⟨m,u,hm⟩ := h (c n)
    rw [← (gaussian_eval_integral (hG n)).2]
    simp only [map_sub]
    rw [integral_sub (gaussian_eval_integral hm).1 (gaussian_eval_integral hφ).1, (gaussian_eval_integral hφ).2,← kernelMean_coords h]
  have hz : Tendsto (fun n=>M (comb U (c n))-a) atTop (𝓝 0) := hzero.congr he
  have hlim := ((M.continuous.tendsto φ).comp hc).sub_const a
  exact sub_eq_zero.1 (tendsto_nhds_unique hlim hz)

end IGBlueprint.Lib.N21_2
