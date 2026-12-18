import IGBlueprint.Lib.N21_1PairRadialWarmWindow
import IGBlueprint.Lib.N21_1PairEndpointDrop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

abbrev RawState (a : CircleWord) := ℝ × (a.Idx → ℝ)

def rawStateGap (a : CircleWord) (z : RawState a) (i : a.Idx) : ℝ :=
  z.2 i+a.offset i-z.1

def rawStatePath (a : CircleWord) (z : RawState a) : Radial :=
  ⟨fun _ => z.1,fun n _ => if hn : n<a.data.length then z.2 ⟨n,hn⟩ else 0,⊤⟩

@[simp] theorem rawStatePath_gap (a : CircleWord) (z : RawState a) (i : a.Idx) (t : ℝ≥0) :
    (rawStatePath a z).gap a i t = rawStateGap a z i := by
  simp [rawStatePath,Radial.gap,rawStateGap]

theorem continuous_rawStateGap (a : CircleWord) (i : a.Idx) :
    Continuous (fun z : RawState a => rawStateGap a z i) := by
  unfold rawStateGap
  fun_prop

/-- The artificial endpoint mark is displaced into the empty side of
the cut. An occupied side retains exactly its original contact group. -/
def warmUpperWidth (a : CircleWord) (ε : ℝ) : ℝ :=
  if ∃ i : a.Idx, a.gap i=2*π then 0 else ε/2

def warmLowerWidth (a : CircleWord) (ε : ℝ) : ℝ :=
  if ∃ i : a.Idx, a.gap i=0 then 0 else ε/2

def warmState (a : CircleWord) (ε : ℝ) (z : RawState a) :
    MarkedPairState (withEndMarks a).Idx :=
  ⟨warmUpperWidth a ε,warmLowerWidth a ε,z.1,fun j =>
    if h : 0<j.val ∧ j.val≤a.data.length then
      let i : a.Idx := ⟨j.val-1,by omega⟩
      if a.gap i=0 ∨ a.gap i=2*π then 0 else z.2 i+a.offset i
    else 0⟩

theorem continuous_warmState (a : CircleWord) (ε : ℝ) :
    Continuous (warmState a ε) := by
  refine continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk ?_))
  apply continuous_pi
  intro j
  change Continuous (fun z : RawState a => (warmState a ε z).2.2.2 j)
  by_cases hj : 0 < j.val ∧ j.val≤a.data.length
  · let i : a.Idx := ⟨j.val-1,by omega⟩
    by_cases hi : a.gap i=0 ∨ a.gap i=2*π
    · simpa only [warmState,dif_pos hj,show a.gap ⟨j.val-1,by omega⟩=0 ∨ a.gap ⟨j.val-1,by omega⟩=2*π from hi,if_true] using
        (continuous_const : Continuous (fun _ : RawState a => (0:ℝ)))
    · have hc : Continuous (fun z : RawState a => z.2 i+a.offset i) := by fun_prop
      simpa only [warmState,dif_pos hj,show ¬(a.gap ⟨j.val-1,by omega⟩=0 ∨ a.gap ⟨j.val-1,by omega⟩=2*π) from hi,if_false] using hc
  · simpa only [warmState,dif_neg hj] using (continuous_const : Continuous (fun _ : RawState a => (0:ℝ)))

@[simp] theorem warmState_original (a : CircleWord) (ε : ℝ) (z : RawState a) (i : a.Idx) :
    (warmState a ε z).2.2.2 (originalEndLabel a i)=
      if a.gap i=0 ∨ a.gap i=2*π then 0 else z.2 i+a.offset i := by
  have h : 0 < (originalEndLabel a i).val ∧ (originalEndLabel a i).val≤a.data.length := by
    change 0 < i.val+1 ∧ i.val+1≤a.data.length
    omega
  simp only [warmState,dif_pos h]
  have he : (⟨(originalEndLabel a i).val-1,by have := i.isLt; change (i.val+1)-1<a.data.length; omega⟩ : a.Idx)=i := by
    apply Fin.ext
    change i.val+1-1=i.val
    omega
  rw [he]

@[simp] theorem warmState_first (a : CircleWord) (ε : ℝ) (z : RawState a) :
    (warmState a ε z).2.2.2 (firstEndMark a)=0 := by
  simp [warmState,firstEndMark]

@[simp] theorem warmState_last (a : CircleWord) (ε : ℝ) (z : RawState a) :
    (warmState a ε z).2.2.2 (lastEndMark a)=0 := by
  simp [warmState,lastEndMark]

/-- The original force path starts at exactly the prescribed raw state. -/
theorem warmState_angle (a : CircleWord) (ε : ℝ) (z : RawState a)
    (hPattern : ∀ i : a.Idx, (a.gap i=0 ↔ rawStateGap a z i=0) ∧
      (a.gap i=2*π ↔ rawStateGap a z i=2*π)) (i : a.Idx) :
    markedLiftAngle (withEndMarks a) (originalEndLabel a i).val (warmState a ε z)=z.2 i := by
  unfold markedLiftAngle
  simp only [dif_pos (originalEndLabel a i).isLt]
  change (if (withEndMarks a).gap (originalEndLabel a i)=0 then
      z.1+warmLowerWidth a ε-(withEndMarks a).offset (originalEndLabel a i)
    else if (withEndMarks a).gap (originalEndLabel a i)=2*π then
      z.1+2*π-warmUpperWidth a ε-(withEndMarks a).offset (originalEndLabel a i)
    else (warmState a ε z).2.2.2 (originalEndLabel a i)-(withEndMarks a).offset (originalEndLabel a i))=z.2 i
  rw [withEndMarks_gap,withEndMarks_offset]
  by_cases h₀ : a.gap i=0
  · simp only [h₀,if_true]
    have hh : warmLowerWidth a ε=0 := if_pos ⟨i,h₀⟩
    have hz := (hPattern i).1.1 h₀
    change z.1+warmLowerWidth a ε-a.offset i=z.2 i
    rw [hh]
    unfold rawStateGap at hz
    linarith
  · simp only [h₀,if_false]
    by_cases h₁ : a.gap i=2*π
    · simp only [h₁,if_true]
      have hh : warmUpperWidth a ε=0 := if_pos ⟨i,h₁⟩
      have hz := (hPattern i).2.1 h₁
      change z.1+2*π-warmUpperWidth a ε-a.offset i=z.2 i
      rw [hh]
      unfold rawStateGap at hz
      linarith
    · simp only [h₁,if_false,warmState_original,h₀,false_or]
      ring

theorem warmState_gap (a : CircleWord) (ε : ℝ) (z : RawState a)
    (hPattern : ∀ i : a.Idx, (a.gap i=0 ↔ rawStateGap a z i=0) ∧
      (a.gap i=2*π ↔ rawStateGap a z i=2*π)) (i : a.Idx) :
    (radialMarkedLift (withEndMarks a) (fun _ => warmState a ε z)).gap
      (withEndMarks a) (originalEndLabel a i) 0=rawStateGap a z i := by
  change markedLiftAngle (withEndMarks a) (originalEndLabel a i).val (warmState a ε z)+
    (withEndMarks a).offset (originalEndLabel a i)-z.1=rawStateGap a z i
  rw [warmState_angle a ε z hPattern i,withEndMarks_offset]
  rfl

end IGBlueprint.Lib.N21_1Pair
