import IGBlueprint.Lib.N22_1KnownTilt
import IGBlueprint.Lib.N22_1GivenIntensity

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Normalize the tilted conditional measure on precisely the records
where its weight is positive and finite. A default Markov kernel on
null records makes the result globally measurable. -/
theorem given_intensity_tilt_ae {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {H : Ω→X} {F : Ω→Y} (hH : Measurable H) (hF : Measurable F)
    [SigmaFinite (P.map H)] {K : Kernel X Y} [IsMarkovKernel K] (h : Given P H F K)
    {d : Y→ℝ≥0∞} (hd : Measurable d)
    (hN : ∀ᵐ z∂P.map H,(∫⁻ y,d y∂K z)≠0 ∧ (∫⁻ y,d y∂K z)≠∞) :
    let N := fun z=>∫⁻ y,d y∂K z
    let Q := P.withDensity (d∘F)
    ∃ L : Kernel X Y,∃ _ : IsMarkovKernel L,
      Q.map H=(P.map H).withDensity N ∧ Given Q H F L ∧
      ∀ᵐ z∂P.map H,(K z).withDensity d=N z • L z := by
  intro N Q
  have hNm : Measurable N := hd.lintegral_kernel
  let A := {z | N z≠0 ∧ N z≠∞}
  have hA : MeasurableSet A := (measurableSet_eq_fun hNm measurable_const).compl.inter (measurableSet_eq_fun hNm measurable_const).compl
  have hD : Measurable (Function.uncurry fun z y=>d y/N z) :=
    (hd.comp measurable_snd).div (hNm.comp measurable_fst)
  let J := K.withDensity (fun z y=>d y/N z)
  let L := Kernel.piecewise hA J K
  haveI : IsMarkovKernel L := by
    constructor
    intro z
    rw [Kernel.piecewise_apply]
    split_ifs with hz
    · constructor
      change J z univ=1
      rw [Kernel.withDensity_apply _ hD,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const' (N z)⁻¹ d (ENNReal.inv_ne_top.2 hz.1)]
      exact ENNReal.mul_inv_cancel hz.1 hz.2
    · infer_instance
  have he : ∀ᵐ z∂P.map H,(K z).withDensity d=N z • L z := by
    filter_upwards [hN] with z hz
    rw [Kernel.piecewise_apply,if_pos (show z∈A from hz)]
    ext B hB
    rw [Measure.smul_apply,Kernel.withDensity_apply _ hD,withDensity_apply _ hB,withDensity_apply _ hB]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const' (N z)⁻¹ d (ENNReal.inv_ne_top.2 hz.1),smul_eq_mul,←mul_assoc]
    change (∫⁻ y in B,d y∂K z)= (N z*(∫⁻ y in B,d y∂K z))*(N z)⁻¹
    rw [mul_comm (N z),mul_assoc,ENNReal.mul_inv_cancel hz.1 hz.2,mul_one]
  obtain ⟨hQmap,hGiven⟩ := given_known_tilt hH hF (given_sigmaFinite_pair hH hF h) hd hNm he
  exact ⟨L,inferInstance,hQmap,hGiven,he⟩

end IGBlueprint.Lib.N22_1
