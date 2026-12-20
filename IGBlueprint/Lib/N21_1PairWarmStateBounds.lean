import IGBlueprint.Lib.N21_1PairWarmState

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

theorem warmWidth_bounds {a : CircleWord} {ε : ℝ} (hε : 0<ε)
    (hNoOpp : ¬((∃ i : a.Idx,a.gap i=0) ∧ (∃ i : a.Idx,a.gap i=2*π))) :
    (0≤warmUpperWidth a ε ∧ warmUpperWidth a ε≤ε/2) ∧
    (0≤warmLowerWidth a ε ∧ warmLowerWidth a ε≤ε/2) ∧
    ε/2≤warmUpperWidth a ε+warmLowerWidth a ε := by
  unfold warmUpperWidth warmLowerWidth
  split_ifs with hu hl hl
  · exact (hNoOpp ⟨hl,hu⟩).elim
  · constructor
    · constructor <;> linarith
    · constructor
      · constructor <;> linarith
      · linarith
  · constructor
    · constructor <;> linarith
    · constructor
      · constructor <;> linarith
      · linarith
  · constructor
    · constructor <;> linarith
    · constructor
      · constructor <;> linarith
      · linarith

theorem warmState_regular (a : CircleWord) (ε : ℝ) (z : RawState a)
    (j : (withEndMarks a).Idx)
    (hj : (withEndMarks a).gap j=0 ∨ (withEndMarks a).gap j=2*π) :
    (warmState a ε z).2.2.2 j=0 := by
  rcases withEndMarks_label_cases a j with rfl | ⟨i,rfl⟩ | rfl
  · exact warmState_first a ε z
  · have hi : a.gap i=0 ∨ a.gap i=2*π := by simpa only [withEndMarks_gap] using hj
    simp only [warmState_original,hi,if_true]
  · exact warmState_last a ε z

theorem warmState_margin (a : CircleWord) (ε : ℝ) (z : RawState a)
    (hMargin : ∀ i : a.Idx, ¬(a.gap i=0 ∨ a.gap i=2*π) →
      rawStateGap a z i ∈ Icc (2*ε) (2*π-2*ε))
    (j : (withEndMarks a).Idx)
    (hj : ¬((withEndMarks a).gap j=0 ∨ (withEndMarks a).gap j=2*π)) :
    (warmState a ε z).2.2.2 j-(warmState a ε z).2.2.1 ∈ Icc (2*ε) (2*π-2*ε) := by
  rcases withEndMarks_label_cases a j with rfl | ⟨i,rfl⟩ | rfl
  · exact (hj (Or.inl (firstEndMark_gap a))).elim
  · have hi : ¬(a.gap i=0 ∨ a.gap i=2*π) := by simpa only [withEndMarks_gap] using hj
    simpa only [warmState_original,hi,if_false,show (warmState a ε z).2.2.1=z.1 from rfl,rawStateGap] using hMargin i hi
  · exact (hj (Or.inr (lastEndMark_gap a))).elim

/-- The displaced artificial marks remain outside every original mark. -/
theorem warmState_order {a : CircleWord} {ε : ℝ} (hε : 0<ε) (hεπ : ε<π)
    {z : RawState a} (hOrder : Monotone (rawStateGap a z))
    (hRange : ∀ i, rawStateGap a z i ∈ Icc 0 (2*π))
    (hPattern : ∀ i : a.Idx, (a.gap i=0 ↔ rawStateGap a z i=0) ∧
      (a.gap i=2*π ↔ rawStateGap a z i=2*π))
    (hMargin : ∀ i : a.Idx, ¬(a.gap i=0 ∨ a.gap i=2*π) →
      rawStateGap a z i ∈ Icc (2*ε) (2*π-2*ε)) :
    Monotone (fun j : (withEndMarks a).Idx =>
      (radialMarkedLift (withEndMarks a) (fun _ => warmState a ε z)).gap (withEndMarks a) j 0) := by
  let g (j : (withEndMarks a).Idx) :=
    (radialMarkedLift (withEndMarks a) (fun _ => warmState a ε z)).gap (withEndMarks a) j 0
  have hg₀ : g (firstEndMark a)=warmLowerWidth a ε := by
    simp [g,radialMarkedLift_gap,firstEndMark_gap,warmState]
  have hg₁ : g (lastEndMark a)=2*π-warmUpperWidth a ε := by
    have hp : (2*π:ℝ)≠0 := by positivity
    simp [g,radialMarkedLift_gap,lastEndMark_gap,hp,warmState]
  have hgi (i : a.Idx) : g (originalEndLabel a i)=rawStateGap a z i :=
    warmState_gap a ε z hPattern i
  have hLow (i : a.Idx) : warmLowerWidth a ε≤rawStateGap a z i := by
    unfold warmLowerWidth
    split_ifs with hl
    · exact (hRange i).1
    · by_cases hu : a.gap i=2*π
      · rw [(hPattern i).2.1 hu]
        linarith
      · have h := (hMargin i (fun h => h.elim (fun h' => hl ⟨i,h'⟩) hu)).1
        linarith
  have hHigh (i : a.Idx) : rawStateGap a z i≤2*π-warmUpperWidth a ε := by
    unfold warmUpperWidth
    split_ifs with hu
    · simpa only [sub_zero] using (hRange i).2
    · by_cases hl : a.gap i=0
      · rw [(hPattern i).1.1 hl]
        linarith
      · have h := (hMargin i (fun h => h.elim hl (fun h' => hu ⟨i,h'⟩))).2
        linarith
  have hEnds : warmLowerWidth a ε≤2*π-warmUpperWidth a ε := by
    unfold warmLowerWidth warmUpperWidth
    split_ifs <;> linarith
  change Monotone g
  intro i j hij
  rcases withEndMarks_label_cases a i with rfl | ⟨i,rfl⟩ | rfl
  · rcases withEndMarks_label_cases a j with rfl | ⟨j,rfl⟩ | rfl
    · exact le_rfl
    · rw [hg₀,hgi]; exact hLow j
    · rw [hg₀,hg₁]; exact hEnds
  · rcases withEndMarks_label_cases a j with rfl | ⟨j,rfl⟩ | rfl
    · change i.val+1≤0 at hij; omega
    · rw [hgi,hgi]
      change i.val+1≤j.val+1 at hij
      exact hOrder (show i≤j from by change i.val≤j.val; omega)
    · rw [hgi,hg₁]; exact hHigh i
  · rcases withEndMarks_label_cases a j with rfl | ⟨j,rfl⟩ | rfl
    · change a.data.length+1≤0 at hij; omega
    · change a.data.length+1≤j.val+1 at hij; omega
    · exact le_rfl

end IGBlueprint.Lib.N21_1Pair
