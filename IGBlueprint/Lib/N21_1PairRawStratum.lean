import IGBlueprint.Lib.N21_1PairRawCut

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

abbrev RawStratumIndex (a : CircleWord) := Finset a.Idx × Finset a.Idx × ℕ

def rawMargin (n : ℕ) : ℝ := (1/20:ℝ)/(n+1)

theorem rawMargin_pos (n : ℕ) : 0 < rawMargin n := by
  unfold rawMargin
  positivity

theorem rawMargin_small (n : ℕ) : rawMargin n≤1/20 := by
  unfold rawMargin
  apply div_le_self (by norm_num)
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem rawMargin_antitone : Antitone rawMargin := by
  intro n m h
  unfold rawMargin
  gcongr

def rawStratum (a : CircleWord) (d : RawStratumIndex a) : Set (RawState a) :=
  ⋂ i : a.Idx, (fun z => rawStateGap a z i) ⁻¹' (if i∈d.1 then {(0:ℝ)} else
    if i∈d.2.1 then {2*π} else Icc (2*rawMargin d.2.2) (2*π-2*rawMargin d.2.2))

theorem measurableSet_rawStratum (a : CircleWord) (d : RawStratumIndex a) :
    MeasurableSet (rawStratum a d) := by
  apply MeasurableSet.iInter
  intro i
  apply (continuous_rawStateGap a i).measurable
  split_ifs
  · exact measurableSet_singleton _
  · exact measurableSet_singleton _
  · exact measurableSet_Icc

theorem rawStratum_pattern {a : CircleWord} {d : RawStratumIndex a} {z₀ z : RawState a}
    (h₀ : z₀∈rawStratum a d) (h : z∈rawStratum a d) (i : a.Idx) :
    (rawStateGap a z₀ i=0 ↔ rawStateGap a z i=0) ∧
    (rawStateGap a z₀ i=2*π ↔ rawStateGap a z i=2*π) := by
  have h₀i := (mem_iInter.1 h₀) i
  have hi := (mem_iInter.1 h) i
  simp only [mem_preimage] at h₀i hi
  have hε := rawMargin_pos d.2.2
  split_ifs at h₀i hi
  · rw [mem_singleton_iff] at h₀i hi
    simp only [h₀i,hi,iff_self,and_self]
  · rw [mem_singleton_iff] at h₀i hi
    simp only [h₀i,hi,iff_self,and_self]
  · have h₀l : 0<rawStateGap a z₀ i := by linarith [h₀i.1]
    have hl : 0<rawStateGap a z i := by linarith [hi.1]
    have h₀u : rawStateGap a z₀ i<2*π := by linarith [h₀i.2]
    have hu : rawStateGap a z i<2*π := by linarith [hi.2]
    simp [ne_of_gt h₀l,ne_of_gt hl,ne_of_lt h₀u,ne_of_lt hu]

theorem rawStratum_margin {a : CircleWord} {d : RawStratumIndex a} {z₀ z : RawState a}
    (h₀ : z₀∈rawStratum a d) (h : z∈rawStratum a d) {i : a.Idx}
    (hi : ¬(rawStateGap a z₀ i=0 ∨ rawStateGap a z₀ i=2*π)) :
    rawStateGap a z i∈Icc (2*rawMargin d.2.2) (2*π-2*rawMargin d.2.2) := by
  have h₀i := (mem_iInter.1 h₀) i
  have hzi := (mem_iInter.1 h) i
  simp only [mem_preimage] at h₀i hzi
  split_ifs at h₀i hzi
  · exact (hi (Or.inl (mem_singleton_iff.1 h₀i))).elim
  · exact (hi (Or.inr (mem_singleton_iff.1 h₀i))).elim
  · exact hzi

theorem exists_rawMargin {g : ℝ} (hl : 0<g) (hu : g<2*π) :
    ∃ n : ℕ, g∈Icc (2*rawMargin n) (2*π-2*rawMargin n) := by
  obtain ⟨n,hn,hinv⟩ := Real.exists_nat_pos_inv_lt
    (lt_min hl (sub_pos.2 hu) : 0 < min g (2*π-g))
  have hbound : 2*rawMargin n≤(n:ℝ)⁻¹ := by
    unfold rawMargin
    rw [← mul_div_assoc,inv_eq_one_div]
    have hnp : 0<(n:ℝ) := Nat.cast_pos.2 hn
    calc
      2*(1/20:ℝ)/((n:ℝ)+1) ≤ 1/((n:ℝ)+1) := by gcongr <;> norm_num
      _ ≤ 1/(n:ℝ) := by gcongr; linarith
  refine ⟨n,?_⟩
  exact ⟨hbound.trans (hinv.le.trans (min_le_left _ _)),
    by linarith [hbound,hinv.le.trans (min_le_right g (2*π-g))]⟩

theorem exists_rawStratum (a : CircleWord) (z : RawState a)
    (hRange : ∀ i, rawStateGap a z i∈Icc 0 (2*π)) :
    ∃ d : RawStratumIndex a, z∈rawStratum a d := by
  have he (i : a.Idx) : ∃ n : ℕ, ¬(rawStateGap a z i=0 ∨ rawStateGap a z i=2*π) →
      rawStateGap a z i∈Icc (2*rawMargin n) (2*π-2*rawMargin n) := by
    by_cases hi : rawStateGap a z i=0 ∨ rawStateGap a z i=2*π
    · exact ⟨0,fun h => (h hi).elim⟩
    · obtain ⟨n,hn⟩ := exists_rawMargin (lt_of_le_of_ne (hRange i).1 (Ne.symm (not_or.1 hi).1))
        (lt_of_le_of_ne (hRange i).2 (not_or.1 hi).2)
      exact ⟨n,fun _ => hn⟩
  choose n hn using he
  let d : RawStratumIndex a := (Finset.univ.filter (fun i => rawStateGap a z i=0),
    Finset.univ.filter (fun i => rawStateGap a z i=2*π),Finset.univ.sup n)
  refine ⟨d,mem_iInter.2 fun i => ?_⟩
  simp only [mem_preimage]
  by_cases hl : rawStateGap a z i=0
  · simp [d,hl]
  · by_cases hu : rawStateGap a z i=2*π
    · simp [d,hl,hu]
    · have hmi := hn i (not_or.2 ⟨hl,hu⟩)
      have hle : rawMargin d.2.2≤rawMargin (n i) :=
        rawMargin_antitone (Finset.le_sup (f := n) (Finset.mem_univ i))
      have hm : rawStateGap a z i∈Icc (2*rawMargin d.2.2) (2*π-2*rawMargin d.2.2) :=
        ⟨by linarith [hmi.1],by linarith [hmi.2]⟩
      simpa only [d,Finset.mem_filter,Finset.mem_univ,true_and,hl,hu,if_false] using hm

end IGBlueprint.Lib.N21_1Pair
