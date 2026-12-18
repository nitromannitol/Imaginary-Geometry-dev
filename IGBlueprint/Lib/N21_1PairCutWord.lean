import IGBlueprint.Lib.N21_1PairGapShift

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- The cut word retains precisely the original finite label set. -/
theorem cutWord_length (R : Radial) (a : CircleWord) (s : ℝ≥0) :
    (R.atCut a s).data.length = a.data.length := by simp [Radial.atCut]

def cutLabel (R : Radial) (a : CircleWord) (s : ℝ≥0) : a.Idx ≃ (R.atCut a s).Idx :=
  finCongr (cutWord_length R a s).symm

@[simp] theorem cutLabel_val (R : Radial) (a : CircleWord) (s : ℝ≥0) (i : a.Idx) :
    (cutLabel R a s i).val = i.val := rfl

@[simp] theorem cutLabel_v (R : Radial) (a : CircleWord) (s : ℝ≥0) (i : a.Idx) :
    (R.atCut a s).v (cutLabel R a s i) = R.V i.val s := by
  simp [CircleWord.v,Radial.atCut,cutLabel] <;> rfl

@[simp] theorem cutLabel_ρ (R : Radial) (a : CircleWord) (s : ℝ≥0) (i : a.Idx) :
    (R.atCut a s).ρ (cutLabel R a s i) = a.ρ i := by
  simp [CircleWord.ρ,Radial.atCut,cutLabel] <;> rfl

@[simp] theorem cutLabel_turns (R : Radial) (a : CircleWord) (s : ℝ≥0) (i : a.Idx) :
    (R.atCut a s).turns (cutLabel R a s i) = a.turns i := by
  simp [CircleWord.turns,Radial.atCut,cutLabel] <;> rfl

@[simp] theorem cutLabel_offset (R : Radial) (a : CircleWord) (s : ℝ≥0) (i : a.Idx) :
    (R.atCut a s).offset (cutLabel R a s i) = a.offset i := by
  simp [CircleWord.offset]

@[simp] theorem cutLabel_gap (R : Radial) (a : CircleWord) (s : ℝ≥0) (i : a.Idx) :
    (R.atCut a s).gap (cutLabel R a s i) = R.gap a i s := by
  simp [CircleWord.gap,Radial.gap,show (R.atCut a s).w = R.W s from rfl]

/-- The gap of a recentered radial solution uses exactly the original
cut label at the translated clock. -/
theorem rest_gap_cutLabel (R : Radial) (a : CircleWord) (s : ℝ≥0) (i : a.Idx) :
    (R.rest s).gap (R.atCut a s) (cutLabel R a s i) = fun t => R.gap a i (s+t) := by
  funext t
  simp [Radial.gap,Radial.rest]

/-- Cutting a restarted path again gives the same word as cutting the
original path at the sum of the two clocks. -/
theorem rest_atCut (R : Radial) (a : CircleWord) (s t : ℝ≥0) :
    (R.rest s).atCut (R.atCut a s) t = R.atCut a (s+t) := by
  change CircleWord.mk (R.W (s+t)) (List.ofFn fun j : (R.atCut a s).Idx =>
    (R.V j.val (s+t),(R.atCut a s).ρ j,(R.atCut a s).turns j)) =
    CircleWord.mk (R.W (s+t)) (List.ofFn fun i : a.Idx => (R.V i.val (s+t),a.ρ i,a.turns i))
  apply congrArg (CircleWord.mk (R.W (s+t)))
  apply List.ext_getElem
  · simp [cutWord_length]
  · intro n hn hn'
    let i : a.Idx := ⟨n,by simpa only [List.length_ofFn] using hn'⟩
    let j : (R.atCut a s).Idx := ⟨n,by simpa only [List.length_ofFn] using hn⟩
    simp only [List.getElem_ofFn]
    change (R.V j.val (s+t),(R.atCut a s).ρ j,(R.atCut a s).turns j) = (R.V i.val (s+t),a.ρ i,a.turns i)
    rw [show j = cutLabel R a s i from Fin.ext rfl,cutLabel_val,cutLabel_ρ,cutLabel_turns]

/-- At every strictly positive time, the actual frozen cut word cannot
have simultaneous marks at both cut endpoints. -/
theorem cutWord_no_opposite_contacts {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hs : R.solves q μ a B) {t : ℝ≥0} (hpos : 0 < t)
    (ht : (t:ℝ≥0∞) ≤ R.life) :
    ¬ ((∃ i : (R.atCut a t).Idx, (R.atCut a t).gap i = 0) ∧
      (∃ j : (R.atCut a t).Idx, (R.atCut a t).gap j = 2*π)) := by
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  obtain ⟨i',rfl⟩ := (cutLabel R a t).surjective i
  obtain ⟨j',rfl⟩ := (cutLabel R a t).surjective j
  rw [cutLabel_gap] at hi hj
  have hh := radial_gap_distance_lt_turn hs i' j' hpos ht
  rw [hi,hj,zero_sub,abs_neg,abs_of_pos (by positivity : 0 < 2*π)] at hh
  exact (lt_irrefl _) hh

end IGBlueprint.Lib.N21_1Pair
