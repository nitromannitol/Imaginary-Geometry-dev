import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Lib.N22_1GivenWeight

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Integrate any nonnegative test through a given conditional
kernel, retaining the chosen measurable record set. -/
theorem given_set_lintegral {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} [IsFiniteMeasure P] {H : Ω→X} {F : Ω→Y}
    (hH : Measurable H) (hF : Measurable F) {K : Kernel X Y} [IsMarkovKernel K]
    (hK : Given P H F K) {A : Set X} (hA : MeasurableSet A) {g : Y→ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x in H ⁻¹' A,g (F x)∂P)=∫⁻ x in H ⁻¹' A,∫⁻ y,g y∂K (H x)∂P := by
  have hJoint := N22_1.given_sigmaFinite_pair hH hF hK
  let φ := fun z : X×Y=>A.indicator (fun _=>1) z.1*g z.2
  have hφ : Measurable φ := ((measurable_const.indicator hA).comp measurable_fst).mul (hg.comp measurable_snd)
  have he := congrArg (fun μ : Measure (X×Y)=>∫⁻ z,φ z∂μ) hJoint
  rw [lintegral_map hφ (hH.prodMk hF),Measure.lintegral_compProd hφ] at he
  have hLeft : (fun x : Ω=>φ (H x,F x))=(H ⁻¹' A).indicator (fun x=>g (F x)) := by
    funext x
    by_cases hx : H x∈A <;> simp [φ,hx]
  have hRight (z : X) : (∫⁻ y,φ (z,y)∂K z)=A.indicator (fun z=>∫⁻ y,g y∂K z) z := by
    by_cases hz : z∈A <;> simp [φ,hz]
  simp only [hLeft,hRight,lintegral_indicator (hH hA),lintegral_indicator hA] at he
  rw [←setLIntegral_map hA (K.measurable_lintegral hg) hH] at he
  exact he

/-- A common exterior glue kernel in every marked history fiber
implies that the exact compact-exit path kernel depends only on the
retained field. The full field outside that observation adds no
further conditioning on the path. -/
theorem full_field_path_kernel {Ω X Y A R : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace R] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω→X} {F : Ω→Y} {obs : Y→A} {r : X→R}
    (hH : Measurable H) (hF : Measurable F) (ho : Measurable obs) (hr : Measurable r)
    {K : Kernel X Y} [IsMarkovKernel K] (hK : Given P H F K)
    (L : Kernel A Y) [IsMarkovKernel L]
    (hL : ∀ᵐ x∂P,Given (K (H x)) obs id L)
    (T : Kernel A R) [IsMarkovKernel T] (hT : Given P (obs∘F) (r∘H) T) :
    Given P F (r∘H) (T.comap obs ho) := by
  have hG (A₀ : Set R) (B₀ : Set Y) (hA : MeasurableSet A₀) (hB : MeasurableSet B₀) :
      P {x | r (H x)∈A₀ ∧ F x∈B₀}=∫⁻ x in (r∘H) ⁻¹' A₀,L (obs (F x)) B₀∂P := by
    have he := hK.2.2.2.2 (r ⁻¹' A₀) B₀ (hr hA) hB
    have hInt : ∀ᵐ x∂P,K (H x) B₀=∫⁻ y,L (obs y) B₀∂K (H x) := by
      filter_upwards [hL] with x hx
      have h := hx.2.2.2.2 univ B₀ MeasurableSet.univ hB
      simpa only [mem_univ,true_and,id,preimage_univ,Measure.restrict_univ,Set.setOf_mem_eq] using h
    rw [he]
    have h1 : (∫⁻ x in H ⁻¹' (r ⁻¹' A₀),K (H x) B₀∂P)=
        ∫⁻ x in H ⁻¹' (r ⁻¹' A₀),∫⁻ y,L (obs y) B₀∂K (H x)∂P :=
      lintegral_congr_ae (ae_restrict_of_ae hInt)
    rw [h1,←given_set_lintegral hH hF hK (hr hA) ((L.measurable_coe hB).comp ho)]
    rfl
  have hGlue : Given P (obs∘F) F L := by
    refine ⟨(ho.comp hF).aemeasurable,hF.aemeasurable,L.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
    intro A₀ B₀ hA hB
    -- The gluing formula extends to functions of the retained field
    -- by the fiber law, using the same conditional integration.
    have hInt : ∀ᵐ x∂P,K (H x) (obs ⁻¹' A₀∩B₀)=∫⁻ y in obs ⁻¹' A₀,L (obs y) B₀∂K (H x) := by
      filter_upwards [hL] with x hx
      exact hx.2.2.2.2 A₀ B₀ hA hB
    have h1 := hK.2.2.2.2 univ (obs ⁻¹' A₀∩B₀) MeasurableSet.univ ((ho hA).inter hB)
    simp only [mem_univ,true_and,preimage_univ,Measure.restrict_univ] at h1
    change P (F ⁻¹' (obs ⁻¹' A₀∩B₀))=_
    rw [h1,lintegral_congr_ae hInt]
    have hM : Measurable ((obs ⁻¹' A₀).indicator fun y=>L (obs y) B₀) := ((L.measurable_coe hB).comp ho).indicator (ho hA)
    simp_rw [←lintegral_indicator (ho hA)]
    have h2 := given_set_lintegral hH hF hK (A:=univ) MeasurableSet.univ hM
    simp only [preimage_univ,Measure.restrict_univ] at h2
    rw [←h2]
    have he : (fun x=>(obs ⁻¹' A₀).indicator (fun y=>L (obs y) B₀) (F x))=((obs∘F) ⁻¹' A₀).indicator (fun x=>L (obs (F x)) B₀) := by
      funext x; by_cases hx : obs (F x)∈A₀ <;> simp [hx]
    rw [he,lintegral_indicator ((ho.comp hF) hA)]
  refine ⟨hF.aemeasurable,(hr.comp hH).aemeasurable,(T.comap obs ho).measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro A₀ B₀ hA hB
  have hTweight := N22_1.given_weight_observation (ho.comp hF) (hr.comp hH) T hT (L.measurable_coe hA)
  have hLweight := N22_1.given_weight_observation (ho.comp hF) hF L hGlue (T.measurable_coe hB)
  have he₁ := hTweight.2.2.2.2 univ B₀ MeasurableSet.univ hB
  have he₂ := hLweight.2.2.2.2 univ A₀ MeasurableSet.univ hA
  simp only [mem_univ,true_and,preimage_univ,Measure.restrict_univ] at he₁ he₂
  change P {x | F x∈A₀ ∧ r (H x)∈B₀} = ∫⁻ x in F ⁻¹' A₀,T (obs (F x)) B₀∂P
  rw [show {x | F x∈A₀ ∧ r (H x)∈B₀}={x | r (H x)∈B₀ ∧ F x∈A₀} by ext x; simp [and_comm],hG B₀ A₀ hB hA]
  rw [←withDensity_apply _ ((hr.comp hH) hB),he₁,
    lintegral_withDensity_eq_lintegral_mul _ ((L.measurable_coe hA).comp (ho.comp hF)) ((T.measurable_coe hB).comp (ho.comp hF))]
  rw [←withDensity_apply _ (hF hA),he₂,
    lintegral_withDensity_eq_lintegral_mul _ ((T.measurable_coe hB).comp (ho.comp hF)) ((L.measurable_coe hA).comp (ho.comp hF))]
  exact lintegral_congr fun _=>mul_comm _ _

end IGBlueprint.Lib.N28_2
