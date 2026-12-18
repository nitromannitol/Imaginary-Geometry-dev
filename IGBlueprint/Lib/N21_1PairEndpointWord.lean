import IGBlueprint.Lib.N21_1PairCodeKilling

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Insert weight-zero marks at the two ends of the angular cut.
These marks permit the common two-ended local construction regardless
of which endpoints were occupied by the original word. -/
def withEndMarks (a : CircleWord) : CircleWord :=
  ⟨a.w,(a.w,0,(0:ℤ)) :: (a.data++[(a.w,0,(1:ℤ))])⟩

theorem withEndMarks_length (a : CircleWord) : (withEndMarks a).data.length=a.data.length+2 := by
  simp [withEndMarks] <;> omega

def firstEndMark (a : CircleWord) : (withEndMarks a).Idx := ⟨0,by simp [withEndMarks]⟩

def lastEndMark (a : CircleWord) : (withEndMarks a).Idx := ⟨a.data.length+1,by rw [withEndMarks_length]; omega⟩

def originalEndLabel (a : CircleWord) (i : a.Idx) : (withEndMarks a).Idx :=
  ⟨i.val+1,by rw [withEndMarks_length]; omega⟩

theorem withEndMarks_label_data (a : CircleWord) (i : a.Idx) :
    (withEndMarks a).data.get (originalEndLabel a i)=a.data.get i := by
  change ((a.w,0,(0:ℤ)) :: (a.data++[(a.w,0,(1:ℤ))]))[i.val+1]=a.data[i.val]
  simp only [List.getElem_cons_succ,List.getElem_append_left i.isLt]

theorem withEndMarks_first_data (a : CircleWord) :
    (withEndMarks a).data.get (firstEndMark a)=(a.w,0,0) := rfl

theorem withEndMarks_last_data (a : CircleWord) :
    (withEndMarks a).data.get (lastEndMark a)=(a.w,0,1) := by
  change ((a.w,0,(0:ℤ)) :: (a.data++[(a.w,0,(1:ℤ))]))[a.data.length+1]=(a.w,0,1)
  simp [List.getElem_append_right (show a.data.length≤a.data.length from le_rfl)]

@[simp] theorem withEndMarks_v (a : CircleWord) (i : a.Idx) :
    (withEndMarks a).v (originalEndLabel a i)=a.v i := by exact congrArg (fun p : ℝ × ℝ × ℤ => p.1) (withEndMarks_label_data a i)

@[simp] theorem withEndMarks_ρ (a : CircleWord) (i : a.Idx) :
    (withEndMarks a).ρ (originalEndLabel a i)=a.ρ i := by exact congrArg (fun p : ℝ × ℝ × ℤ => p.2.1) (withEndMarks_label_data a i)

@[simp] theorem withEndMarks_turns (a : CircleWord) (i : a.Idx) :
    (withEndMarks a).turns (originalEndLabel a i)=a.turns i := by exact congrArg (fun p : ℝ × ℝ × ℤ => p.2.2) (withEndMarks_label_data a i)

@[simp] theorem withEndMarks_offset (a : CircleWord) (i : a.Idx) :
    (withEndMarks a).offset (originalEndLabel a i)=a.offset i := by simp [CircleWord.offset]

@[simp] theorem withEndMarks_gap (a : CircleWord) (i : a.Idx) :
    (withEndMarks a).gap (originalEndLabel a i)=a.gap i := by
  simp only [CircleWord.gap,withEndMarks_v,withEndMarks_offset,show (withEndMarks a).w=a.w from rfl]

@[simp] theorem firstEndMark_gap (a : CircleWord) : (withEndMarks a).gap (firstEndMark a)=0 := by
  change ((withEndMarks a).data.get (firstEndMark a)).1+2*π*((withEndMarks a).data.get (firstEndMark a)).2.2-a.w=0
  rw [withEndMarks_first_data]
  norm_num

@[simp] theorem lastEndMark_gap (a : CircleWord) : (withEndMarks a).gap (lastEndMark a)=2*π := by
  change ((withEndMarks a).data.get (lastEndMark a)).1+2*π*((withEndMarks a).data.get (lastEndMark a)).2.2-a.w=2*π
  rw [withEndMarks_last_data]
  norm_num <;> ring

@[simp] theorem firstEndMark_ρ (a : CircleWord) : (withEndMarks a).ρ (firstEndMark a)=0 := by
  exact congrArg (fun p : ℝ × ℝ × ℤ => p.2.1) (withEndMarks_first_data a)

@[simp] theorem lastEndMark_ρ (a : CircleWord) : (withEndMarks a).ρ (lastEndMark a)=0 := by
  exact congrArg (fun p : ℝ × ℝ × ℤ => p.2.1) (withEndMarks_last_data a)

theorem withEndMarks_label_cases (a : CircleWord) (i : (withEndMarks a).Idx) :
    i=firstEndMark a ∨ (∃ j : a.Idx, i=originalEndLabel a j) ∨ i=lastEndMark a := by
  have hi : i.val<a.data.length+2 := by simpa only [withEndMarks_length] using i.isLt
  by_cases h₀ : i.val=0
  · exact Or.inl (Fin.ext h₀)
  · by_cases h₁ : i.val=a.data.length+1
    · exact Or.inr (Or.inr (Fin.ext h₁))
    · let j : a.Idx := ⟨i.val-1,by omega⟩
      exact Or.inr (Or.inl ⟨j,Fin.ext (by change i.val=i.val-1+1; omega)⟩)

theorem originalEndLabel_injective (a : CircleWord) : Function.Injective (originalEndLabel a) := by
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change i.val+1=j.val+1 at hh
  omega

/-- Summing over the augmented word with zero endpoint terms retains
precisely the finite original sum. -/
theorem sum_withEndMarks (a : CircleWord) (f : (withEndMarks a).Idx → ℝ)
    (h₀ : f (firstEndMark a)=0) (h₁ : f (lastEndMark a)=0) :
    (∑ i : (withEndMarks a).Idx, f i)=∑ i : a.Idx, f (originalEndLabel a i) := by
  classical
  rw [← Finset.sum_image (originalEndLabel_injective a).injOn]
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro i hi hnot
  rcases withEndMarks_label_cases a i with h | ⟨j,hj⟩ | h
  · rwa [h]
  · exact (hnot (Finset.mem_image.2 ⟨j,Finset.mem_univ j,hj.symm⟩)).elim
  · rwa [h]

/-- Adding the weight-zero endpoint marks preserves the ordered word. -/
theorem withEndMarks_ordered {a : CircleWord} (ha : a.ordered) : (withEndMarks a).ordered := by
  have hπ : 0 ≤ (2*π:ℝ) := by positivity
  have hbounds (i : (withEndMarks a).Idx) : (withEndMarks a).gap i ∈ Icc 0 (2*π) := by
    rcases withEndMarks_label_cases a i with rfl | ⟨j,rfl⟩ | rfl
    · simp [hπ]
    · simpa only [withEndMarks_gap] using ha.2 j
    · simp [hπ]
  refine ⟨fun i j hij => ?_,hbounds⟩
  rcases withEndMarks_label_cases a i with rfl | ⟨i,rfl⟩ | rfl
  · rw [firstEndMark_gap]; exact (hbounds j).1
  · rcases withEndMarks_label_cases a j with rfl | ⟨j,rfl⟩ | rfl
    · change i.val+1≤0 at hij; omega
    · rw [withEndMarks_gap,withEndMarks_gap]
      change i.val+1≤j.val+1 at hij
      exact ha.1 (show i≤j from by change i.val≤j.val; omega)
    · rw [withEndMarks_gap,lastEndMark_gap]; exact (ha.2 i).2
  · rcases withEndMarks_label_cases a j with rfl | ⟨j,rfl⟩ | rfl
    · change a.data.length+1≤0 at hij; omega
    · change a.data.length+1≤j.val+1 at hij
      omega
    · exact le_rfl

theorem withEndMarks_atGap (a : CircleWord) (x : ℝ) :
    (withEndMarks a).atGap x=a.atGap x := by
  classical
  unfold CircleWord.atGap
  rw [sum_withEndMarks a (fun i => if (withEndMarks a).gap i=x then (withEndMarks a).ρ i else 0)
    (by simp) (by simp)]
  simp only [withEndMarks_gap,withEndMarks_ρ]

theorem withEndMarks_killed (a : CircleWord) : (withEndMarks a).killed ↔ a.killed := by
  simp only [CircleWord.killed,withEndMarks_atGap]

end IGBlueprint.Lib.N21_1Pair
