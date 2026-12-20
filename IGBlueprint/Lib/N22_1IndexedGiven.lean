import IGBlueprint.Lib.N22_1GivenSum
import IGBlueprint.Lib.N21_2GivenCondDistrib

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

/-- A measurable countable index selects a measurable family of
record-dependent values. -/
theorem measurable_select {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {n : X→ι} (hn : Measurable n) {f : ι→X→Y} (hf : ∀ i,Measurable (f i)) :
    Measurable (fun x=>f (n x) x) := by
  intro B hB
  have he : (fun x=>f (n x) x) ⁻¹' B=⋃ i,n ⁻¹' {i}∩f i ⁻¹' B := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    constructor
    · intro hx;exact ⟨n x,rfl,hx⟩
    · rintro ⟨i,rfl,hx⟩;exact hx
  rw [he]
  exact MeasurableSet.iUnion fun i=>(hn (measurableSet_singleton i)).inter (hf i hB)

def indexedKernel {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {n : X→ι} (hn : Measurable n) (K : ι→Kernel X Y) : Kernel X Y :=
  ⟨fun x=>K (n x) x,measurable_select hn fun i=>(K i).measurable⟩

instance indexedKernel_isMarkov {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {n : X→ι} (hn : Measurable n) (K : ι→Kernel X Y) [∀ i,IsMarkovKernel (K i)] :
    IsMarkovKernel (indexedKernel hn K) := ⟨fun x=>show IsProbabilityMeasure (K (n x) x) from inferInstance⟩

/-- Assemble a single conditional law from countably many measurable
record slices. Each piece can have a separately constructed kernel. -/
theorem given_indexed {Ω X Y ι : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {P : Measure Ω} {H : Ω→X} {F : Ω→Y} (hH : AEMeasurable H P) (hF : AEMeasurable F P)
    {n : X→ι} (hn : Measurable n) (K : ι→Kernel X Y) [∀ i,IsMarkovKernel (K i)]
    (h : ∀ i,Given (P.restrict (H ⁻¹' (n ⁻¹' {i}))) H F (K i)) :
    Given P H F (indexedKernel hn K) := by
  let H' := hH.mk H
  let F' := hF.mk F
  have hHm := hH.measurable_mk
  have hFm := hF.measurable_mk
  let E (i : ι) := H' ⁻¹' (n ⁻¹' {i})
  have hE (i : ι) : MeasurableSet (E i) := hHm (hn (measurableSet_singleton i))
  let Q (i : ι) := P.restrict (E i)
  have hQ (i : ι) : Q i=P.restrict (H ⁻¹' (n ⁻¹' {i})) := by
    apply Measure.restrict_congr_set
    filter_upwards [hH.ae_eq_mk] with x hx
    change H x=H' x at hx
    simp only [E,mem_preimage,mem_singleton_iff,←hx]
  have hGiven (i : ι) : Given (Q i) H' F' (K i) := by
    rw [hQ]
    exact RMk.given_congr (h i) (ae_restrict_of_ae hH.ae_eq_mk) (ae_restrict_of_ae hF.ae_eq_mk)
  let L := indexedKernel hn K
  have hKG (i : ι) : Given (Q i) H' F' L := by
    refine ⟨hHm.aemeasurable,hFm.aemeasurable,L.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
    intro B C hB hC
    rw [(hGiven i).2.2.2.2 B C hB hC]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (ae_restrict_mem (hE i))] with x hx
    change n (H' x)=i at hx
    change K i (H' x) C=K (n (H' x)) (H' x) C
    rw [hx]
  have hsum : Measure.sum Q=P := by
    have hU : ⋃ i,E i=univ := by ext x;simp [E]
    have hd : Pairwise (Disjoint on E) := by
      intro i j hij
      apply Set.disjoint_left.2
      intro x hx hy
      change n (H' x)=i at hx
      change n (H' x)=j at hy
      exact hij (hx.symm.trans hy)
    rw [←Measure.restrict_iUnion hd hE,hU,Measure.restrict_univ]
  have hG : Given P H' F' L := hsum ▸ given_sum hHm hFm L hKG
  exact RMk.given_congr hG hH.ae_eq_mk.symm hF.ae_eq_mk.symm

end IGBlueprint.Lib.N22_1
