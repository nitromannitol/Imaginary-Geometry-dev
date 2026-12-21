import IGBlueprint.Lib.N22_1TiltMarginal
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Sub

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2

/-- Any joint experiment with marginals absolutely continuous to
two reference probability measures is dominated by an actual
coupling of those references. A positive joint density first
makes both marginals submeasures, and the residual product
completes their masses. No independence of the original pair
is imposed. -/
theorem dominated_pair_completion {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X×Y)} [IsProbabilityMeasure P] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : P.map Prod.fst≪μ) (hν : P.map Prod.snd≪ν) :
    ∃ Q : Measure (X×Y),IsProbabilityMeasure Q ∧ Q.map Prod.fst=μ ∧ Q.map Prod.snd=ν ∧ P≪Q := by
  let d₁ := (P.map Prod.fst).rnDeriv μ
  let d₂ := (P.map Prod.snd).rnDeriv ν
  let w := fun z : X×Y=>(max 1 (max (d₁ z.1) (d₂ z.2)))⁻¹
  have hd₁ : Measurable d₁ := Measure.measurable_rnDeriv _ _
  have hd₂ : Measurable d₂ := Measure.measurable_rnDeriv _ _
  have hw : Measurable w := (measurable_const.max ((hd₁.comp measurable_fst).max (hd₂.comp measurable_snd))).ennreal_inv
  let A := P.withDensity w
  have hw₁ : ∀ z,w z≤1 := fun z=>by simpa [w] using ENNReal.inv_le_inv.2 (le_max_left 1 (max (d₁ z.1) (d₂ z.2)))
  have hAP : A≤P := by
    rw [←withDensity_one P]
    exact withDensity_mono (ae_of_all _ hw₁)
  letI : IsFiniteMeasure A := isFiniteMeasure_of_le P hAP
  have hAC : P≪A := by
    have h₁ := ae_of_ae_map measurable_fst.aemeasurable (hμ.ae_le (Measure.rnDeriv_lt_top (P.map Prod.fst) μ))
    have h₂ := ae_of_ae_map measurable_snd.aemeasurable (hν.ae_le (Measure.rnDeriv_lt_top (P.map Prod.snd) ν))
    apply withDensity_absolutelyContinuous' hw.aemeasurable
    filter_upwards [h₁,h₂] with z hz₁ hz₂
    exact ENNReal.inv_ne_zero.2 (max_lt (by simp) (max_lt hz₁ hz₂)).ne
  have hA₁ : A.map Prod.fst≤μ := by
    have hLe : A≤P.withDensity ((fun x=> (d₁ x)⁻¹)∘Prod.fst) :=
      withDensity_mono (ae_of_all _ (fun z=>ENNReal.inv_le_inv.2 ((le_max_left _ _).trans (le_max_right _ _)))))
    have h := Measure.map_mono hLe measurable_fst
    rw [N22_1.map_withDensity_read measurable_fst hd₁.ennreal_inv] at h
    refine h.trans ?_
    rw [←show μ.withDensity d₁=P.map Prod.fst from Measure.withDensity_rnDeriv_eq _ _ hμ]
    exact withDensity_inv_same_le hd₁.aemeasurable
  have hA₂ : A.map Prod.snd≤ν := by
    have hLe : A≤P.withDensity ((fun x=> (d₂ x)⁻¹)∘Prod.snd) :=
      withDensity_mono (ae_of_all _ (fun z=>ENNReal.inv_le_inv.2 ((le_max_right _ _).trans (le_max_right _ _)))))
    have h := Measure.map_mono hLe measurable_snd
    rw [N22_1.map_withDensity_read measurable_snd hd₂.ennreal_inv] at h
    refine h.trans ?_
    rw [←show ν.withDensity d₂=P.map Prod.snd from Measure.withDensity_rnDeriv_eq _ _ hν]
    exact withDensity_inv_same_le hd₂.aemeasurable
  let μ₀ := μ-A.map Prod.fst
  let ν₀ := ν-A.map Prod.snd
  let m := 1-A univ
  have hμ₀ : μ₀ univ=m := by rw [μ₀,Measure.sub_apply MeasurableSet.univ hA₁,measure_univ,
    Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]
  have hν₀ : ν₀ univ=m := by rw [ν₀,Measure.sub_apply MeasurableSet.univ hA₂,measure_univ,
    Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ]
  have hmTop : m≠∞ := (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have hComple₁ : μ₀+A.map Prod.fst=μ := Measure.sub_add_cancel_of_le hA₁
  have hComple₂ : ν₀+A.map Prod.snd=ν := Measure.sub_add_cancel_of_le hA₂
  by_cases hm : m=0
  · have hμz : μ₀=0 := Measure.measure_univ_eq_zero.1 (hμ₀.trans hm)
    have hνz : ν₀=0 := Measure.measure_univ_eq_zero.1 (hν₀.trans hm)
    have h₁ : A.map Prod.fst=μ := by simpa [hμz] using hComple₁
    have h₂ : A.map Prod.snd=ν := by simpa [hνz] using hComple₂
    letI : IsProbabilityMeasure (A.map Prod.fst) := h₁.symm ▸ inferInstance
    exact ⟨A,(Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 inferInstance,h₁,h₂,hAC⟩
  let Q := A+m⁻¹ • (μ₀.prod ν₀)
  have hQ₁ : Q.map Prod.fst=μ := by
    rw [Q,Measure.map_add _ _ measurable_fst,Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_fst_prod,hν₀,
      smul_smul,ENNReal.inv_mul_cancel hm hmTop,one_smul,add_comm,hComple₁]
  have hQ₂ : Q.map Prod.snd=ν := by
    rw [Q,Measure.map_add _ _ measurable_snd,Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_snd_prod,hμ₀,
      smul_smul,ENNReal.inv_mul_cancel hm hmTop,one_smul,add_comm,hComple₂]
  letI : IsProbabilityMeasure (Q.map Prod.fst) := hQ₁.symm ▸ inferInstance
  exact ⟨Q,(Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 inferInstance,hQ₁,hQ₂,
    hAC.trans (Measure.absolutelyContinuous_of_le (le_add_right le_rfl))⟩

end IGBlueprint.Lib.N28_2
