import IGBlueprint.Lib.N21_1DiskMaximal

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Select the first violation among any finite set of chronologically
ordered observations. A conditional median lower bound against a common
terminal exceptional event controls their entire union, without a factor
for the number of observations. It extends to any countable index set. -/
theorem measure_iUnion_of_median {Ω I : Type} [mΩ : MeasurableSpace Ω]
    [LinearOrder I] [Countable I] {P : Measure Ω}
    (G : I → MeasurableSpace Ω) (hG : Monotone G) (hb : ∀ i,G i ≤ mΩ)
    (V : I → Set Ω) (hV : ∀ i,MeasurableSet[G i] (V i))
    (E : Set Ω) (hE : MeasurableSet E)
    (hmed : ∀ i A,MeasurableSet[G i] A → A ⊆ V i → P A ≤ 2*P (A∩E)) :
    P (⋃ i,V i) ≤ 2*P E := by
  classical
  let W (s : Finset I) := ⋃ i∈s,V i
  have hfin (s : Finset I) : P (W s) ≤ 2*P E := by
    let A (i : I) : Set Ω := V i \ ⋃ j∈s.filter (· < i),V j
    have hA (i : I) : MeasurableSet[G i] (A i) := by
      refine (hV i).diff (MeasurableSet.biUnion (s.filter (· < i)).countable_toSet fun j hj => ?_)
      exact hG (Finset.mem_filter.1 hj).2.le _ (hV j)
    have hAV (i : I) : A i ⊆ V i := diff_subset
    have hp : PairwiseDisjoint (↑s : Set I) A := by
      intro i hi j hj hne
      apply Set.disjoint_left.2
      intro ω hi' hj'
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · exact hj'.2 (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨Finset.mem_filter.2 ⟨hi,hlt⟩,hi'.1⟩⟩)
      · exact hi'.2 (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨Finset.mem_filter.2 ⟨hj,hlt⟩,hj'.1⟩⟩)
    have hW : W s=⋃ i∈s,A i := by
      ext ω
      simp only [W,mem_iUnion]
      refine ⟨fun ⟨i,hi,hω⟩ => ?_,fun ⟨i,hi,hω⟩ => ⟨i,hi,hAV i hω⟩⟩
      let ss := s.filter fun j => ω∈V j
      have hss : ss.Nonempty := ⟨i,Finset.mem_filter.2 ⟨hi,hω⟩⟩
      let j := ss.min' hss
      have hj := Finset.mem_filter.1 (Finset.min'_mem ss hss)
      refine ⟨j,hj.1,hj.2,?_⟩
      rintro h
      obtain ⟨k,hk⟩ := mem_iUnion.1 h
      obtain ⟨hk,hk'⟩ := mem_iUnion.1 hk
      have hkj := Finset.mem_filter.1 hk
      exact (not_lt_of_ge (Finset.min'_le ss k (Finset.mem_filter.2 ⟨hkj.1,hk'⟩))) hkj.2
    have hpd : PairwiseDisjoint (↑s : Set I) (fun i => A i∩E) := by
      intro i hi j hj hij
      exact (hp hi hj hij).mono inter_subset_left inter_subset_left
    rw [hW,measure_biUnion_finset hp (fun i _ => hb i _ (hA i))]
    calc (∑ i∈s,P (A i)) ≤ ∑ i∈s,2*P (A i∩E) := Finset.sum_le_sum fun i _ => hmed i _ (hA i) (hAV i)
      _ = 2*P (⋃ i∈s,A i∩E) := by rw [← Finset.mul_sum,measure_biUnion_finset hpd (fun i _ => (hb i _ (hA i)).inter hE)]
      _ ≤ 2*P E := by gcongr; exact iUnion₂_subset fun i _ => inter_subset_right
  have he : (⋃ i,V i)=⋃ s : Finset I,W s := by
    ext ω
    simp only [W,mem_iUnion]
    exact ⟨fun ⟨i,hi⟩ => ⟨{i},i,Finset.mem_singleton_self _,hi⟩,fun ⟨_,i,_,hi⟩ => ⟨i,hi⟩⟩
  rw [he]
  have hd : Directed (· ⊆ ·) W := by
    intro s t
    refine ⟨s∪t,?_,?_⟩ <;> intro ω hω <;> simp only [W,mem_iUnion] at hω ⊢
    · obtain ⟨i,hi,hω⟩ := hω
      exact ⟨i,Finset.mem_union.2 (Or.inl hi),hω⟩
    · obtain ⟨i,hi,hω⟩ := hω
      exact ⟨i,Finset.mem_union.2 (Or.inr hi),hω⟩
  rw [hd.measure_iUnion]
  exact iSup_le hfin

end IGBlueprint.Lib.N21_1Pair
