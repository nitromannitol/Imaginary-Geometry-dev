import IGBlueprint.Lib.N22_1GivenWeight

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A finite absolute center restriction preserves every later
conditional field law whenever the initial center has a Borel read
from the later history. The density depends on that history alone. -/
theorem given_center_slab {Ω H Y : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace Y] {P : Measure Ω} {R : Ω→H} {F : Ω→Y}
    (hR : Measurable R) (hF : Measurable F) (K : Kernel H Y) [IsMarkovKernel K]
    (hK : Given P R F K) {C : Ω→ℝ} (hC : Measurable C)
    (hV : P.map C=volume) {g : H→ℝ} (hg : Measurable g) (hEq : C=ᵐ[P] g∘R)
    {a b : ℝ} (hab : a<b) :
    let Q := (ENNReal.ofReal (b-a))⁻¹ • P.restrict (C ⁻¹' Icc a b)
    IsProbabilityMeasure Q ∧ Given Q R F K ∧ Q≪P := by
  intro Q
  have hS : MeasurableSet (C ⁻¹' Icc a b) := hC measurableSet_Icc
  have hm : P (C ⁻¹' Icc a b)=ENNReal.ofReal (b-a) := by
    rw [←Measure.map_apply hC measurableSet_Icc,hV,Real.volume_Icc]
  have hpos : ENNReal.ofReal (b-a)≠0 := ENNReal.ofReal_ne_zero_iff.2 (sub_pos.2 hab)
  have hQ : IsProbabilityMeasure Q := by
    constructor
    rw [show Q=(ENNReal.ofReal (b-a))⁻¹ • P.restrict (C ⁻¹' Icc a b) from rfl,
      Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,hm,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top
  let d₀ : ℝ→ℝ≥0∞ := (Icc a b).indicator (fun _=>(ENNReal.ofReal (b-a))⁻¹)
  have hd₀ : Measurable d₀ := measurable_const.indicator measurableSet_Icc
  have he : Q=P.withDensity (d₀∘C) := by
    ext S hS'
    rw [show Q=(ENNReal.ofReal (b-a))⁻¹ • P.restrict (C ⁻¹' Icc a b) from rfl,
      Measure.smul_apply,Measure.restrict_apply hS',withDensity_apply _ hS']
    have hd : d₀∘C=(C ⁻¹' Icc a b).indicator (fun _=>(ENNReal.ofReal (b-a))⁻¹) := rfl
    rw [hd,lintegral_indicator hS,Measure.restrict_restrict hS,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    rw [inter_comm]
    rfl
  have he' : Q=P.withDensity ((d₀∘g)∘R) := by
    rw [he]
    exact withDensity_congr_ae (hEq.mono fun x hx=>congrArg d₀ hx)
  refine ⟨hQ,?_,?_⟩
  · rw [he']
    exact given_weight_observation hR hF K hK (hd₀.comp hg)
  · rw [he]
    exact withDensity_absolutelyContinuous _ _

end IGBlueprint.Lib.N22_1
