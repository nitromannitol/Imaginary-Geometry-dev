import IGBlueprint.Lib.N22_1GaussianReader
import IGBlueprint.Lib.N22_1SharedChar
import IGBlueprint.Lib.N22_1PlaneAmbientLaw
import IGBlueprint.Lib.GivenOutput

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 LQGMetric

/-- The conditional scalar law identifies the image of its field kernel. -/
theorem given_eval_kernel_eq {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Window}
    {A : Ω→H} (hA : Measurable A) {F : Ω→Fld U}
    (K : Kernel H (Fld U)) [IsMarkovKernel K] (hK : Given P A F K)
    (φ : Test U) {r : H→ℝ} (hr : Measurable r) {v : ℝ≥0}
    (hP : Given P A (fun ω=>F ω φ) (fun z=>gaussianReal (r z) v)) :
    ∀ᵐ z∂P.map A,(K z).map (fun T=>T φ)=gaussianReal (r z) v := by
  let f (T : Fld U) := T φ
  have hf : Measurable f := measurable_distOn_apply _
  let K₁ := K.map f
  let K₂ : Kernel H ℝ := (Kernel.id ×ₖ Kernel.const H (gaussianReal 0 v)).map
    (fun z : H×ℝ=>r z.1+z.2)
  have hK₂ (z : H) : K₂ z=gaussianReal (r z) v := by
    have hm : Measurable (fun z : H×ℝ=>r z.1+z.2) := (hr.comp measurable_fst).add measurable_snd
    rw [Kernel.map_apply _ hm,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,Measure.map_map hm measurable_prodMk_left]
    change (gaussianReal 0 v).map (fun y=>r z+y)=_
    rw [gaussianReal_map_const_add,zero_add]
  letI : IsMarkovKernel K₁ := Kernel.IsMarkovKernel.map _ hf
  letI : IsMarkovKernel K₂ := ⟨fun z=>by rw [hK₂];infer_instance⟩
  have hG₁ : Given P A (f∘F) K₁ :=
    N20_0.given_kernel_congr (N29_2.given_comp_output hK hf) (ae_of_all _ fun z=>(Kernel.map_apply K hf z).symm)
  have hG₂ : Given P A (f∘F) K₂ :=
    N20_0.given_kernel_congr hP (ae_of_all _ fun z=>(hK₂ z).symm)
  obtain ⟨κ,hκ,hκK,hFG⟩ := N1_1.map_pair_eq_compProd hG₁
  obtain ⟨η,hη,hηK,hFG'⟩ := N1_1.map_pair_eq_compProd hG₂
  letI := hκ
  letI := hη
  have he : P.map A ⊗ₘ K₁=P.map A ⊗ₘ K₂ := by
    rw [←Measure.compProd_congr hκK,←Measure.compProd_congr hηK,←hFG,←hFG']
  have hEq := Kernel.ae_eq_of_compProd_eq he
  filter_upwards [hEq] with z hz
  rwa [Kernel.map_apply K hf z,hK₂] at hz

/-- Common scalar Gaussian readers for the countable linear combination
tests identify the entire conditional field kernel. -/
theorem shared_gaussian_kernel {Ω Ξ H : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {U : Window} {A : Ω→H} {B : Ξ→H} (hA : Measurable A) (hB : Measurable B)
    (hEq : Equivalent (P.map A) (Q.map B))
    {F : Ω→Fld U} {G : Ξ→Fld U}
    (K L : Kernel H (Fld U)) [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : Given P A F K) (hL : Given Q B G L)
    (hShared : ∀ c : CoordJ,∃ r : H→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given P A (fun ω=>F ω (comb U c)) (fun z=>gaussianReal (r z) v) ∧
      Given Q B (fun ω=>G ω (comb U c)) (fun z=>gaussianReal (r z) v)) :
    K=ᵐ[Q.map B] L := by
  choose r v hr hP hQ using hShared
  have hK' (c : CoordJ) := given_eval_kernel_eq hA K hK (comb U c) (hr c) (hP c)
  have hL' (c : CoordJ) := given_eval_kernel_eq hB L hL (comb U c) (hr c) (hQ c)
  filter_upwards [ae_all_iff.2 (fun c=>hEq.2.ae_le (hK' c)),ae_all_iff.2 hL'] with z hz hw
  apply fld_measure_eq_of_comb_char
  intro c
  rw [←integral_map (measurable_distOn_apply (comb U c)).aemeasurable continuous_cis.measurable.aestronglyMeasurable,hz c,
    ←integral_map (measurable_distOn_apply (comb U c)).aemeasurable continuous_cis.measurable.aestronglyMeasurable,hw c]

end IGBlueprint.Lib.N22_1
