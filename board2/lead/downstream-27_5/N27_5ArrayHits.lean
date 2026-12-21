import IGBlueprint.Lib.N27_5FamilyKernel
import IGBlueprint.Lib.N27_5RecruitmentProbability

/-! Repeated copies of one label may occur at arbitrary distinct
indices of the full ordinary array. This retains the same single
array on which the other countable survey and helper tests hold. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_5ArrayHits
open N27_5FamilyKernel

/-- Independent coordinates at a fixed injective list of array
indices hit a positive event whenever all those coordinates have
the chosen common marginal. -/
theorem ae_hit_copies {X : Type*} [MeasurableSpace X]
    (μ : ℕ→Measure X) [∀ i,IsProbabilityMeasure (μ i)]
    (e : ℕ→ℕ) (he : Function.Injective e) (ν : Measure X) [IsProbabilityMeasure ν]
    (hμ : ∀ i,μ (e i)=ν) {S : Set X} (hS : MeasurableSet S) (hpos : 0<ν S) :
    ∀ᵐ a∂Measure.infinitePi μ,∃ j,a (e j)∈S := by
  let P := Measure.infinitePi μ
  let B : Set (ℕ→X) := {a | ¬∃ j,a (e j)∈S}
  have hle (n : ℕ) : P B≤(ν Sᶜ)^n := by
    let I := (Finset.range n).map ⟨e,he⟩
    calc
      P B≤P ((I:Set ℕ).pi (fun _=>Sᶜ)) := by
        apply measure_mono
        intro a ha j hj hhit
        obtain ⟨k,_,rfl⟩ := Finset.mem_map.1 hj
        exact ha ⟨k,hhit⟩
      _=(ν Sᶜ)^n := by
        rw [Measure.infinitePi_pi _ (fun _ _=>hS.compl)]
        rw [Finset.prod_map]
        simp only [Function.Embedding.coeFn_mk,hμ,Finset.prod_const,Finset.card_range]
  have hlt : ν Sᶜ<1 := by
    rw [prob_compl_eq_one_sub hS]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  have hzero : P B=0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) (Eventually.of_forall hle)) bot_le
  exact ae_iff.2 hzero

/-- A fixed complete field may select any positive label, depending
on the original observation and the completed field. Repeated
copies of each label then succeed on the entire conditional array. -/
theorem ae_conditional_array_hit {A X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    (K : ℕ→Kernel A X) [∀ i,IsMarkovKernel (K i)]
    {H : Y→A} (hH : Measurable H) {P : Measure Y} [IsProbabilityMeasure P]
    (e : ℕ→ℕ→ℕ) (he : ∀ i,Function.Injective (e i))
    (hCopy : ∀ i j,K (e i j)=K (e i 0))
    (S : ℕ→Set (Y×X)) (hS : ∀ i,MeasurableSet (S i))
    {D : Set Y} (hD : MeasurableSet D)
    (hPos : ∀ᵐ y∂P,y∈D→∃ i,0<K (e i 0) (H y) {x | (y,x)∈S i}) :
    ∀ᵐ p∂P ⊗ₘ (productKernel K).comap H hH,
      p.1∈D→∃ i j,(p.1,p.2 (e i j))∈S i := by
  have hGood : MeasurableSet {p : Y×(ℕ→X) |
      p.1∈D→∃ i j,(p.1,p.2 (e i j))∈S i} := by
    rw [show {p : Y×(ℕ→X) | p.1∈D→∃ i j,(p.1,p.2 (e i j))∈S i}=
      (Prod.fst ⁻¹' D)ᶜ ∪ ⋃ i,⋃ j,{p | (p.1,p.2 (e i j))∈S i} by ext; simp [imp_iff_not_or]]
    exact (measurable_fst hD).compl.union (MeasurableSet.iUnion fun i=>
      MeasurableSet.iUnion fun j=>
        (measurable_fst.prodMk ((measurable_pi_apply (e i j)).comp measurable_snd)) (hS i))
  apply (Measure.ae_compProd_iff hGood).2
  filter_upwards [hPos] with y hy
  by_cases h : y∈D
  · obtain ⟨i,hi⟩ := hy h
    let ν := K (e i 0) (H y)
    have hHit := ae_hit_copies (fun j=>K j (H y)) (e i) (he i) ν
      (fun j=>by rw [hCopy i j]) (measurable_prodMk_left (hS i)) hi
    exact hHit.mono fun a ⟨j,hj⟩ _=>⟨i,j,hj⟩
  · exact ae_of_all _ fun _ hyD=>(h hyD).elim

end IGBlueprint.Lib.N27_5ArrayHits

#print axioms IGBlueprint.Lib.N27_5ArrayHits.ae_hit_copies
#print axioms IGBlueprint.Lib.N27_5ArrayHits.ae_conditional_array_hit
