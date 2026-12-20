import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1

/-- If a real center of Lebesgue intensity admits arbitrarily close
couplings of its gap with an independent stationary gap, then the joint
intensity is exactly Lebesgue times stationary law. This is the limiting
step of the backwards contraction argument. -/
theorem intensity_eq_product_of_close {ν : Measure (ℝ×ℝ)} {π : Measure ℝ} [IsProbabilityMeasure π]
    (hν : ν.map Prod.fst=volume) (Q : ℕ→Measure (ℝ×ℝ×ℝ))
    (hQ : ∀ n : ℕ,(Q n).map (fun z=>(z.1,z.2.1))=ν)
    (hπ : ∀ n : ℕ,(Q n).map (fun z=>(z.1,z.2.2))=volume.prod π)
    (hclose : ∀ n : ℕ,∀ᵐ z∂Q n,|z.2.1-z.2.2|≤(1:ℝ)/((n:ℝ)+1)) : ν=volume.prod π := by
  let μ : Measure (ℝ×ℝ) := volume.prod π
  have hm : μ.map Prod.fst=volume := by simp [μ]
  have hRect (A : Set ℝ) (hA : MeasurableSet A) (hAf : volume A≠⊤) (b : ℝ) : ν (A×ˢ Iic b)=μ (A×ˢ Iic b) := by
    let E (n : ℕ) := A×ˢ Iic (b+(1:ℝ)/((n:ℝ)+1))
    have hEm (n : ℕ) : MeasurableSet (E n) := hA.prod measurableSet_Iic
    have hAnti : Antitone E := by
      intro n m hnm
      apply Set.prod_mono Subset.rfl (Iic_subset_Iic.2 _)
      have hnm' : (n:ℝ) ≤ (m:ℝ) := Nat.cast_le.2 hnm
      change b+(1:ℝ)/((m:ℝ)+1)≤b+(1:ℝ)/((n:ℝ)+1)
      exact add_le_add_right (one_div_le_one_div_of_le (by positivity : (0:ℝ)<(n:ℝ)+1) (by linarith : (n:ℝ)+1≤(m:ℝ)+1)) b
    have hI : ⋂ n,E n=A×ˢ Iic b := by
      ext z
      simp only [mem_iInter,mem_prod,mem_Iic,E]
      constructor
      · intro hz
        refine ⟨(hz 0).1,?_⟩
        have hlim : Tendsto (fun n : ℕ=>b+(1:ℝ)/((n:ℝ)+1)) atTop (𝓝 b) := by
          simpa only [add_zero] using (tendsto_const_nhds (x:=b)).add tendsto_one_div_add_atTop_nhds_zero_nat
        exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun n=>(hz n).2)
      · rintro ⟨hz,hz'⟩ n
        exact ⟨hz,hz'.trans (le_add_of_nonneg_right (by positivity))⟩
    have hbound (ξ : Measure (ℝ×ℝ)) (hξ : ξ.map Prod.fst=volume) (n : ℕ) : ξ (E n)≠⊤ := by
      apply ne_top_of_le_ne_top hAf
      rw [←hξ,Measure.map_apply measurable_fst hA]
      exact measure_mono fun z hz=>hz.1
    have hμlim := tendsto_measure_iInter_atTop (μ:=μ) (fun n=>(hEm n).nullMeasurableSet) hAnti ⟨0,hbound μ hm 0⟩
    have hνlim := tendsto_measure_iInter_atTop (μ:=ν) (fun n=>(hEm n).nullMeasurableSet) hAnti ⟨0,hbound ν hν 0⟩
    rw [hI] at hμlim hνlim
    have hl (n : ℕ) : ν (A×ˢ Iic b)≤μ (E n) := by
      change ν (A×ˢ Iic b)≤(volume.prod π) (E n)
      rw [←hQ n,←hπ n,Measure.map_apply (measurable_fst.prodMk measurable_snd.fst) (hA.prod measurableSet_Iic),
        Measure.map_apply (measurable_fst.prodMk measurable_snd.snd) (hEm n)]
      apply measure_mono_ae
      filter_upwards [hclose n] with z hz hz'
      change z.1∈A ∧ z.2.1≤b at hz'
      change z.1∈A ∧ z.2.2≤b+(1:ℝ)/((n:ℝ)+1)
      refine ⟨hz'.1,?_⟩
      have h := (abs_le.1 hz).1
      linarith [hz'.2]
    have hr (n : ℕ) : μ (A×ˢ Iic b)≤ν (E n) := by
      change (volume.prod π) (A×ˢ Iic b)≤ν (E n)
      rw [←hπ n,←hQ n,Measure.map_apply (measurable_fst.prodMk measurable_snd.snd) (hA.prod measurableSet_Iic),
        Measure.map_apply (measurable_fst.prodMk measurable_snd.fst) (hEm n)]
      apply measure_mono_ae
      filter_upwards [hclose n] with z hz hz'
      change z.1∈A ∧ z.2.2≤b at hz'
      change z.1∈A ∧ z.2.1≤b+(1:ℝ)/((n:ℝ)+1)
      refine ⟨hz'.1,?_⟩
      have h := (abs_le.1 hz).2
      linarith [hz'.2]
    exact le_antisymm (ge_of_tendsto hμlim (Eventually.of_forall hl)) (ge_of_tendsto hνlim (Eventually.of_forall hr))
  have hRect' (A B : Set ℝ) (hA : MeasurableSet A) (hAf : volume A≠⊤) (hB : MeasurableSet B) : ν (A×ˢ B)=μ (A×ˢ B) := by
    let C := A×ˢ (univ : Set ℝ)
    let ν' := (ν.restrict C).map Prod.snd
    let μ' := (μ.restrict C).map Prod.snd
    haveI : IsFiniteMeasure (ν.restrict C) := by
      constructor
      rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
      rw [show C=Prod.fst ⁻¹' A from Set.ext fun z=>by simp [C]]
      rw [←Measure.map_apply measurable_fst hA,hν]
      exact hAf.lt_top
    haveI : IsFiniteMeasure ν' := inferInstance
    have he (ξ : Measure (ℝ×ℝ)) (D : Set ℝ) (hD : MeasurableSet D) :
        (ξ.restrict C).map Prod.snd D=ξ (A×ˢ D) := by
      rw [Measure.map_apply measurable_snd hD,Measure.restrict_apply (measurable_snd hD)]
      congr 1
      ext z;simp [C,and_comm]
    have hEq : ν'=μ' := Measure.ext_of_Iic ν' μ' fun b=>by rw [he ν _ measurableSet_Iic,he μ _ measurableSet_Iic,hRect A hA hAf b]
    rw [←he ν B hB,←he μ B hB]
    exact congrArg (fun ξ : Measure ℝ=>ξ B) hEq
  symm
  apply Measure.prod_eq
  intro A B hA hB
  let D (n : ℕ) := A∩spanningSets (volume : Measure ℝ) n
  have hD (n : ℕ) : MeasurableSet (D n) := hA.inter (measurableSet_spanningSets _ _)
  have hDu : ⋃ n,D n=A := by simp only [D,←inter_iUnion,iUnion_spanningSets,inter_univ]
  have hU : ⋃ n,D n×ˢ B=A×ˢ B := by rw [←iUnion_prod_const,hDu]
  have hMono : Monotone (fun n=>D n×ˢ B) := fun n m hnm=>Set.prod_mono (inter_subset_inter_right _ (monotone_spanningSets _ hnm)) Subset.rfl
  rw [←Measure.prod_prod,←hU,hMono.measure_iUnion,hMono.measure_iUnion]
  apply iSup_congr
  intro n
  exact hRect' (D n) B (hD n) ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top _ n)).ne hB

end IGBlueprint.Lib.N22_1
