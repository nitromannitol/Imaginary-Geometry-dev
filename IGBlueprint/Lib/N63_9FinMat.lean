import IGBlueprint.Lib.N63_9FinDefs
import IGBlueprint.Lib.N63_7FinTwn
import IGBlueprint.Lib.N63_6FinSde

/-!
# Node 63.9: the attempt at one corner

`matchStep`: the attempt at a corner is the only chord of the twin whose chosen corner it is.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N63_9Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N63_7Fin (Twin)

variable {m : ℤ} {a b : Arrival}

/-- The shift of the attempt is `m` periods. -/
theorem corner_shift (T : Twin m a b) (s : Side) (hi : a.index = b.index + m) (hb : b.index = s.select 1 0) :
    a.cornerShift s = -(m * period b.k) := by
  unfold Arrival.cornerShift arriveHeight
  rw [hi, hb, T.k]
  cases s
  · show -(-1:ℝ) * lam b.k - (lam b.k - period b.k + (((1:ℤ) + m : ℤ) : ℝ) * period b.k) = _
    push_cast; ring
  · show -(1:ℝ) * lam b.k - (-lam b.k + (((0:ℤ) + m : ℤ) : ℝ) * period b.k) = _
    push_cast; ring

/-- The slit data differ by `m` periods. -/
theorem slit_value (T : Twin m a b) (ha : a.b.changes = ∅) (hb : b.b.changes = ∅) (hi : a.index = b.index + m) (t : ℝ) :
    a.slitData.value t = b.slitData.value t + m * period b.k := by
  show (if t < a.corners.1 ∨ a.corners.2 < t then a.angleData.value (value (a.stem.hydroChart (realPt t))).re
      else arriveHeight a.k a.index (if t < a.seam then .left else .right)) =
    (if t < b.corners.1 ∨ b.corners.2 < t then b.angleData.value (value (b.stem.hydroChart (realPt t))).re
      else arriveHeight b.k b.index (if t < b.seam then .left else .right)) + _
  rw [T.corners, T.stem, T.seam, T.k, hi]
  split_ifs with h1
  · exact T.data _ (by rw [ha]; simp) (by rw [hb]; simp)
  · unfold arriveHeight; push_cast; ring
  · unfold arriveHeight; push_cast; ring

theorem slit_changes (T : Twin m a b) (ha : a.b.changes = ∅) (hb : b.b.changes = ∅) : a.slitData.changes = b.slitData.changes := by
  show insert a.corners.1 (insert a.seam (insert a.corners.2 (a.b.changes.image a.oldVertex))) =
    insert b.corners.1 (insert b.seam (insert b.corners.2 (b.b.changes.image b.oldVertex)))
  rw [ha, hb, T.corners, T.seam, Finset.image_empty, Finset.image_empty]

/-- The data of the attempt are the data of the twin. -/
theorem single_data (T : Twin m a b) (ha : a.b.changes = ∅) (hb : b.b.changes = ∅) (s : Side) (hi : a.index = b.index + m)
    (hs : b.index = s.select 1 0) : a.singleData s = (b.viewedData s).withHeight 0 := by
  have h1 : ∀ x, s.sign * a.slitData.value (a.port s + s.sign * x) + s.sign * a.cornerShift s =
      s.sign * b.slitData.value (b.port s + s.sign * x) + 0 := fun x => by
    rw [slit_value T ha hb hi, corner_shift T s hi hs, T.port]; ring
  have h2 : a.slitData.changes.image (fun x => s.sign * (x - a.port s)) = b.slitData.changes.image fun x => s.sign * (x - b.port s) := by
    rw [slit_changes T ha hb, T.port]
  show (⟨_, _⟩ : Steps) = ⟨_, _⟩
  rw [Steps.mk.injEq]
  exact ⟨funext h1, h2⟩

theorem chosen_eq (s : Side) (hs : b.index = s.select 1 0) : b.chosen = s ∧ b.turns = 0 ∧ b.tilt 0 = 0 := by
  have h : b.chosen = s ∧ b.turns = 0 := by
    unfold Arrival.chosen Arrival.turns
    rw [hs]
    cases s
    · exact ⟨ite_eq_right (by show ¬ (1:ℤ) ≤ 0; norm_num), by
        rw [ite_eq_right (by show ¬ (1:ℤ) ≤ 0; norm_num)]; rfl⟩
    · exact ⟨ite_eq_left (by show (0:ℤ) ≤ 0; exact le_rfl), by
        rw [ite_eq_left (by show (0:ℤ) ≤ 0; exact le_rfl)]; rfl⟩
  refine ⟨h.1, h.2, ?_⟩
  unfold Arrival.tilt
  rw [h.2]; simp

/-- The field of the attempt is the field of the twin. -/
theorem single_field (T : Twin m a b) (s : Side) (hi : a.index = b.index + m) (hs : b.index = s.select 1 0)
    (S : Slit a.stem a.z a.x a.port a.seam) : shift (viewed a s) (s.sign * a.cornerShift s) = shift (viewed b s) 0 := by
  have hV : ∀ w ∈ points hWin, w + ((b.port s : ℝ) : ℂ) ∈ points hWin := fun w hw => by
    have h : 0 < w.im := hw
    show 0 < (w + ((b.port s : ℝ) : ℂ)).im
    simpa using h
  have h1 : moveField hWin (a.port s) 0 a.unzipped = shift (moveField hWin (b.port s) 0 b.unzipped) (m * period b.k) := by
    rw [T.unzipped S.hy, T.port]; exact N29_12Fin.move_shift hV _ _
  rw [corner_shift T s hi hs]
  show shift (s.select (N43_3Fin.flip (moveField hWin (a.port s) 0 a.unzipped)) (moveField hWin (a.port s) 0 a.unzipped)) _ =
    shift (s.select (N43_3Fin.flip (moveField hWin (b.port s) 0 b.unzipped)) (moveField hWin (b.port s) 0 b.unzipped)) 0
  rw [h1]
  cases s
  · show shift (N43_3Fin.flip (shift _ _)) ((-1:ℝ) * _) = shift (N43_3Fin.flip _) 0
    rw [N63_6Fin.flip_shift, N21_2.shift_shift_window]; congr 1; ring
  · show shift (shift _ _) ((1:ℝ) * _) = shift _ 0
    rw [N21_2.shift_shift_window]; congr 1; ring

/-- **The attempt at one corner is the only chord of the twin.** -/
theorem matchStep : MatchStep := fun m a b s T ha hb hi hs S => by
  obtain ⟨c1, c2, c3⟩ := chosen_eq s hs
  have hnot : ¬ 0 < b.turns := by rw [c2]; exact lt_irrefl _
  have hw : a.singleWord s = b.word 0 := by
    unfold Arrival.singleWord Arrival.word Arrival.data
    dsimp only
    rw [ite_eq_right hnot, c1, c3, single_data T ha hb s hi hs, T.k]
  refine ⟨hw, fun hl => ?_⟩
  have h1 : attempt a s = chord b 0 := by
    show (if (a.singleWord s).legal then N47_2Fin.jointGraph ((a.k, a.singleWord s), shift (viewed a s) (s.sign*a.cornerShift s)) else _) =
      N47_2Fin.jointGraph ((b.k, b.word 0), N62_7Fin.layer N43_3Fin.flip b 0)
    rw [hw, ite_eq_left hl, single_field T s hi hs S, T.k]
    unfold N62_7Fin.layer
    dsimp only
    rw [ite_eq_right hnot, c1, c3]
  have hpl : a.place s = b.place s := by unfold Arrival.place Arrival.entry; rw [T.stem, T.port]
  show a.stem.join ((attempt a s).map (a.place s)) =
    ((List.range (b.turns+1)).map (N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph b)).foldl Curve.join b.stem
  rw [c2]
  show _ = b.stem.join (N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph b 0)
  unfold N62_7Fin.copy N62_7Fin.inSlit
  rw [ite_eq_right hnot, h1, hpl, T.stem, c1]

end IGBlueprint.Lib.N63_9Fin
