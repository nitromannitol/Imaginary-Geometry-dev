import IGBlueprint.Lib.N22_1GivenSum
import IGBlueprint.Lib.N21_2GivenCondDistrib

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2

/-- A sigma-finite observation law admits a conditional probability
kernel on a standard Borel target, by restricting to finite observable
pieces and using the same disintegration on each piece. -/
theorem exists_sigmaFinite_given {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} {H : Ω→X} {F : Ω→Y}
    (hH : Measurable H) (hF : Measurable F) [SigmaFinite (P.map H)] :
    ∃ K : Kernel X Y,∃ _ : IsMarkovKernel K,Given P H F K := by
  let μ := P.map H
  let n := spanningSetsIndex μ
  have hn : Measurable n := measurableSet_spanningSetsIndex μ
  let A (i : ℕ) := n ⁻¹' {i}
  have hA (i : ℕ) : MeasurableSet (A i) := hn (measurableSet_singleton i)
  let Q (i : ℕ) := P.restrict (H ⁻¹' A i)
  haveI hfin (i : ℕ) : IsFiniteMeasure (Q i) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,←Measure.map_apply hH (hA i)]
    change μ (A i)<⊤
    rw [show A i=disjointed (spanningSets μ) i from preimage_spanningSetsIndex_singleton μ i]
    exact (measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top μ i)
  let κ (i : ℕ) := condDistrib F H (Q i)
  have hκ (i : ℕ) : Given (Q i) H F (κ i) := given_condDistrib hH.aemeasurable hF.aemeasurable
  have hM : Measurable (fun x=>κ (n x) x) := by
    intro B hB
    have he : (fun x=>κ (n x) x) ⁻¹' B=⋃ i:ℕ,A i∩(κ i) ⁻¹' B := by
      ext x
      simp only [mem_preimage,mem_iUnion,mem_inter_iff,A,mem_singleton_iff]
      constructor
      · intro hx;exact ⟨n x,rfl,hx⟩
      · rintro ⟨i,rfl,hx⟩;exact hx
    rw [he]
    exact MeasurableSet.iUnion fun i=>(hA i).inter ((κ i).measurable hB)
  let K : Kernel X Y := ⟨fun x=>κ (n x) x,hM⟩
  haveI : IsMarkovKernel K := ⟨fun x=>show IsProbabilityMeasure (κ (n x) x) from inferInstance⟩
  have hKG (i : ℕ) : Given (Q i) H F K := by
    refine ⟨hH.aemeasurable,hF.aemeasurable,K.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
    intro B C hB hC
    rw [(hκ i).2.2.2.2 B C hB hC]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (ae_restrict_mem (hH (hA i)))] with x hx
    change n (H x)=i at hx
    change κ i (H x) C=κ (n (H x)) (H x) C
    rw [hx]
  refine ⟨K,inferInstance,?_⟩
  have hsum : Measure.sum Q=P := by
    have hU : ⋃ i,H ⁻¹' A i=univ := by ext x;simp [A]
    have hd : Pairwise (Disjoint on fun i : ℕ=>H ⁻¹' A i) := by
      intro i j hij
      apply Set.disjoint_left.2
      intro x hx hy
      change n (H x)=i at hx
      change n (H x)=j at hy
      exact hij (hx.symm.trans hy)
    rw [←Measure.restrict_iUnion hd (fun i=>hH (hA i)),hU,Measure.restrict_univ]
  rw [←hsum]
  exact given_sum hH hF K hKG

end IGBlueprint.Lib.N22_1
