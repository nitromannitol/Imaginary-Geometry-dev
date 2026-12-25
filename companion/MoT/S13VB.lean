import MoT.S13VA
import MoT.Sk13Def

/-!
# 13.V, part B: the length on the chords of a chain, as a measure on the times of the chord in each bead

`beadTime γ e s i`: the lengths of the inner banks of all pieces of the list `e` (on the side `s`) in the bead `i`, carried to the times of the chord.
`start γ r e s i`: the total mass in the beads before `i`. Main formula `bankPos_eq`: the position on the concatenated bank is the sum of both.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0 MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal Classical

namespace MoT.S13V

variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {e : CutData} {s : Side}

/-- The chord in the bead `i`. -/
def crv (r : RawChain (Dec hWin 1)) (i : ℕ) : Curve := Sk13.curveAt r i 0

theorem crv_eq {i : ℕ} {l : ℝ} {h : HField} {c : Fin 1 → Curve} (e : r i = some (l, h, c)) : (fun _ : Fin 1 => crv r i) = c := by
  funext j; rw [Subsingleton.elim j 0]; simp [crv, Sk13.curveAt, e]

/-- What is used of a list of the pieces on the side `s`. -/
structure Listed (r : RawChain (Dec hWin 1)) (s : Side) (e : CutData) : Prop where
  good : ∀ i, (r i).isSome → Good (crv r i) ∧ volume (crv r i).realTrace = 0
  piece : ∀ m, (e.out m).isSome → (r (e.idx m)).isSome ∧ PieceOn (crv r (e.idx m)) s (e.piece m)
  inj : ∀ m m', (e.out m).isSome → (e.out m').isSome → e.idx m = e.idx m' → (e.piece m).U = (e.piece m').U → m = m'
  all : ∀ i, (r i).isSome → ∀ p, PieceOn (crv r i) s p → ∃ m, (e.out m).isSome ∧ e.idx m = i ∧ (e.piece m).U = p.U
  ord : ∀ m m', (e.out m).isSome → (e.out m').isSome → (lab e.out m < lab e.out m' ↔ lab r (e.idx m) < lab r (e.idx m') ∨
    (e.idx m = e.idx m' ∧ (e.piece m).a s.opp < (e.piece m').a s.opp))

theorem listed (hg : ∀ i, (r i).isSome → Good (crv r i) ∧ volume (crv r i).realTrace = 0) (h : e.Of γ half (walls (sideOf s)) r) : Listed r s e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hp : ∀ m, (e.out m).isSome → (r (e.idx m)).isSome ∧ PieceOn (crv r (e.idx m)) s (e.piece m) := fun m hm => by
    obtain ⟨⟨l', g⟩, hg'⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l, h, c, e1, e2, -⟩ := h1 m l' g hg'
    refine ⟨by rw [e1]; rfl, ?_⟩
    show IsPiece half (walls (sideOf s) fun _ : Fin 1 => crv r (e.idx m)) _
    rw [crv_eq e1]; exact e2
  refine ⟨hg, hp, h2, fun i hi p hq => ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨⟨l, h, c⟩, e1⟩ := Option.isSome_iff_exists.1 hi
    refine h3 i l h c e1 p ?_
    have : IsPiece half (walls (sideOf s) fun _ : Fin 1 => crv r i) p := hq
    rwa [crv_eq e1] at this
  · rw [h4 m m' hm hm']
    refine or_congr Iff.rfl (and_congr_right fun he => ?_)
    have h5 := (hp m' hm').2
    rw [← he] at h5
    exact piece_order (hg _ (hp m hm).1).1 (hp m hm).2 h5 .left

/-! ## The measures -/

/-- The length of the inner bank of the piece `m`, on the times of the chord. -/
def bankTime (γ : ℝ) (e : CutData) (s : Side) (m : ℕ) : Measure ℝ := (bankLen γ (fieldAt e.out m) s.opp).map ((e.piece m).u s.opp)

/-- The length on the chord in the bead `i`, from the pieces on the side `s`. -/
def beadTime (γ : ℝ) (e : CutData) (s : Side) (i : ℕ) : Measure ℝ :=
  Measure.sum fun m => if (e.out m).isSome ∧ e.idx m = i then bankTime γ e s m else 0

/-- The length on the chords before the bead `i`. -/
def start (γ : ℝ) (r : RawChain (Dec hWin 1)) (e : CutData) (s : Side) (i : ℕ) : ℝ≥0∞ :=
  ∑' j, if (r j).isSome ∧ lab r j < lab r i then beadTime γ e s j univ else 0

theorem bankLen_restrict (h : HField) (t : Side) : bankLen γ h t = (bankLen γ h t).restrict (Ioi 0) := by
  unfold bankLen; rw [Measure.restrict_restrict measurableSet_Ioi, inter_self]

theorem bankLen_pos (h : HField) (t : Side) : ∀ᵐ x ∂bankLen γ h t, x ∈ Ioi (0 : ℝ) := by
  rw [bankLen_restrict]; exact ae_restrict_mem measurableSet_Ioi

section Piece

variable {c : Curve} {m : ℕ}

theorem aem_u (hp : PieceOn c s (e.piece m)) : AEMeasurable ((e.piece m).u s.opp) (bankLen γ (fieldAt e.out m) s.opp) := by
  rw [bankLen_restrict]; exact (runs_in hp).2.2.2.1.aemeasurable measurableSet_Ioi

theorem bankTime_apply (hp : PieceOn c s (e.piece m)) {A : Set ℝ} (hA : MeasurableSet A) :
    bankTime γ e s m A = bankLen γ (fieldAt e.out m) s.opp {x | 0 < x ∧ (e.piece m).u s.opp x ∈ A} := by
  unfold bankTime
  rw [Measure.map_apply_of_aemeasurable (aem_u hp) hA]
  refine measure_congr ?_
  filter_upwards [bankLen_pos (γ := γ) (fieldAt e.out m) s.opp] with x hx
  exact propext ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

theorem bankTime_univ (hp : PieceOn c s (e.piece m)) : bankTime γ e s m univ = bankTotal γ (fieldAt e.out m) s.opp := by
  unfold bankTime bankTotal
  rw [Measure.map_apply_of_aemeasurable (aem_u hp) MeasurableSet.univ, preimage_univ]

theorem u_mem (hp : PieceOn c s (e.piece m)) {x : ℝ} (hx : 0 < x) :
    (e.piece m).u s.opp x ∈ Ioo ((e.piece m).a s.opp) ((e.piece m).b s.opp) :=
  (runs_in hp).2.2.2.2.2.1 ▸ mem_image_of_mem _ (show x ∈ Ioi (0 : ℝ) from hx)

/-- The mass is on the open time interval of the piece. -/
theorem bankTime_compl (hp : PieceOn c s (e.piece m)) {A : Set ℝ} (hA : MeasurableSet A)
    (h : Disjoint A (Ioo ((e.piece m).a s.opp) ((e.piece m).b s.opp))) : bankTime γ e s m A = 0 := by
  rw [bankTime_apply hp hA]
  refine measure_mono_null (t := ∅) ?_ measure_empty
  rintro x ⟨hx, hx'⟩
  exact disjoint_left.1 h hx' (u_mem hp hx)

theorem bankTime_all (hp : PieceOn c s (e.piece m)) {A : Set ℝ} (hA : MeasurableSet A)
    (h : Ioo ((e.piece m).a s.opp) ((e.piece m).b s.opp) ⊆ A) : bankTime γ e s m A = bankTotal γ (fieldAt e.out m) s.opp := by
  rw [← bankTime_univ hp, ← measure_add_measure_compl hA (μ := bankTime γ e s m),
    bankTime_compl hp hA.compl (disjoint_left.2 fun x h1 h2 => h1 (h h2)), add_zero]

theorem bankTime_Iic (hp : PieceOn c s (e.piece m)) {x : ℝ} (hx : 0 < x) :
    bankTime γ e s m (Iic ((e.piece m).u s.opp x)) = bankLen γ (fieldAt e.out m) s.opp (Ioc 0 x) := by
  rw [bankTime_apply hp measurableSet_Iic]
  congr 1; ext y
  exact and_congr_right fun hy => (runs_in hp).2.2.2.2.1.le_iff_le hy hx

end Piece

/-! ## The position -/

set_option linter.unusedSectionVars false

variable (hL : Listed r s e)
include hL

theorem beadTime_apply {A : Set ℝ} (hA : MeasurableSet A) (i : ℕ) :
    beadTime γ e s i A = ∑' m, if (e.out m).isSome ∧ e.idx m = i then bankTime γ e s m A else 0 := by
  unfold beadTime
  rw [Measure.sum_apply _ hA]
  exact tsum_congr fun m => by split_ifs <;> rfl

theorem beadTime_univ (i : ℕ) :
    beadTime γ e s i univ = ∑' m, if (e.out m).isSome ∧ e.idx m = i then bankTotal γ (fieldAt e.out m) s.opp else 0 := by
  rw [beadTime_apply hL MeasurableSet.univ]
  refine tsum_congr fun m => ?_
  split_ifs with h
  · exact bankTime_univ (hL.piece m h.1).2
  · rfl

theorem start_eq (i : ℕ) : start γ r e s i =
    ∑' m, if (e.out m).isSome ∧ lab r (e.idx m) < lab r i then bankTotal γ (fieldAt e.out m) s.opp else 0 := by
  unfold start
  have h1 : ∀ j, (if (r j).isSome ∧ lab r j < lab r i then beadTime γ e s j univ else 0) =
      ∑' m, if (e.out m).isSome ∧ e.idx m = j ∧ lab r j < lab r i then bankTotal γ (fieldAt e.out m) s.opp else 0 := fun j => by
    split_ifs with h
    · rw [beadTime_univ hL]
      exact tsum_congr fun m => by simp only [h.2, and_true]
    · refine (ENNReal.tsum_eq_zero.2 fun m => ite_eq_right fun h' => h ⟨?_, h'.2.2⟩).symm
      rw [← h'.2.1]; exact (hL.piece m h'.1).1
  simp only [h1]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun m => ?_
  rw [tsum_eq_single (e.idx m) fun j hj => ite_eq_right fun h => hj h.2.1.symm]
  simp only [true_and]

/-- Mass of the bead `i` up to a time in the closed interval of the piece `m`. -/
theorem beadTime_upto {m : ℕ} (hm : (e.out m).isSome) {t : ℝ} (ht : t ∈ Icc ((e.piece m).a s.opp) ((e.piece m).b s.opp)) :
    beadTime γ e s (e.idx m) (Iic t) =
      (∑' j, if (e.out j).isSome ∧ e.idx j = e.idx m ∧ (e.piece j).a s.opp < (e.piece m).a s.opp then bankTotal γ (fieldAt e.out j) s.opp else 0) +
        bankTime γ e s m (Iic t) := by
  have hp := (hL.piece m hm).2
  have hg := (hL.good _ (hL.piece m hm).1).1
  rw [beadTime_apply hL measurableSet_Iic, ← tsum_ite_eq m (fun _ => bankTime γ e s m (Iic t)), ← ENNReal.tsum_add]
  refine tsum_congr fun j => ?_
  by_cases hj : (e.out j).isSome ∧ e.idx j = e.idx m
  swap
  · have h1 : j ≠ m := by rintro rfl; exact hj ⟨hm, rfl⟩
    rw [ite_eq_right hj, ite_eq_right h1, ite_eq_right fun h => hj ⟨h.1, h.2.1⟩, add_zero]
  rw [ite_eq_left hj]
  have hq := (hL.piece j hj.1).2
  rw [hj.2] at hq
  rcases eq_or_ne j m with rfl | hne
  · simp
  rw [ite_eq_right hne, add_zero]
  rcases lt_trichotomy ((e.piece j).a s.opp) ((e.piece m).a s.opp) with h | h | h
  · rw [ite_eq_left ⟨hj.1, hj.2, h⟩]
    exact bankTime_all hq measurableSet_Iic fun v hv => (hv.2.trans_le (before hg hq hp h)).le.trans ht.1
  · exfalso
    obtain ⟨v, hv⟩ := nonempty_Ioo.2 (lt_min (times hp s.opp).2.1 (h ▸ (times hq s.opp).2.1))
    exact hne (hL.inj j m hj.1 hm hj.2 (overlap hg hq hp ⟨h ▸ hv.1, hv.2.trans_le (min_le_right _ _)⟩ ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩))
  · rw [ite_eq_right fun h' => h'.2.2.not_gt h]
    exact bankTime_compl hq measurableSet_Iic
      (disjoint_left.2 fun v hv hv' => ((show v ≤ _ from hv).trans (ht.2.trans (before hg hp hq h))).not_gt hv'.1)

/-- The position at which the piece `m` begins. -/
def first (γ : ℝ) (e : CutData) (s : Side) (m : ℕ) : ℝ≥0∞ :=
  ∑' j, if (e.out j).isSome ∧ lab e.out j < lab e.out m then bankTotal γ (fieldAt e.out j) s.opp else 0

theorem first_eq {m : ℕ} (hm : (e.out m).isSome) : first γ e s m = start γ r e s (e.idx m) +
    ∑' j, if (e.out j).isSome ∧ e.idx j = e.idx m ∧ (e.piece j).a s.opp < (e.piece m).a s.opp then bankTotal γ (fieldAt e.out j) s.opp else 0 := by
  rw [start_eq hL, ← ENNReal.tsum_add]
  refine tsum_congr fun j => ?_
  by_cases hj : (e.out j).isSome
  swap
  · simp [hj]
  have := hL.ord j m hj hm
  by_cases h1 : lab r (e.idx j) < lab r (e.idx m)
  · have h2 : ¬ (e.idx j = e.idx m) := fun h => by rw [h] at h1; exact lt_irrefl _ h1
    rw [ite_eq_left ⟨hj, this.2 (Or.inl h1)⟩, ite_eq_left ⟨hj, h1⟩, ite_eq_right fun h => h2 h.2.1, add_zero]
  · rw [ite_eq_right fun h : _ ∧ _ => h1 h.2, zero_add]
    by_cases h2 : e.idx j = e.idx m ∧ (e.piece j).a s.opp < (e.piece m).a s.opp
    · rw [ite_eq_left ⟨hj, this.2 (Or.inr h2)⟩, ite_eq_left ⟨hj, h2⟩]
    · rw [ite_eq_right fun h : _ ∧ _ => (this.1 h.2).elim h1 h2, ite_eq_right fun h => h2 h.2]

/-- **The position on the concatenated inner bank**: all beads before, and the chord of this bead up to this time. -/
theorem bankPos_eq {m : ℕ} (hm : (e.out m).isSome) {x : ℝ} (hx : 0 < x) :
    bankPos γ e.out s.opp m x = start γ r e s (e.idx m) + beadTime γ e s (e.idx m) (Iic ((e.piece m).u s.opp x)) := by
  have hp := (hL.piece m hm).2
  rw [beadTime_upto hL hm (Ioo_subset_Icc_self (u_mem hp hx)), bankTime_Iic hp hx, ← add_assoc, ← first_eq hL hm]
  rfl

/-- The interval of the piece `m` begins at the position of its first time. -/
theorem first_time {m : ℕ} (hm : (e.out m).isSome) :
    first γ e s m = start γ r e s (e.idx m) + beadTime γ e s (e.idx m) (Iic ((e.piece m).a s.opp)) := by
  have hp := (hL.piece m hm).2
  rw [beadTime_upto hL hm ⟨le_rfl, (times hp _).2.1.le⟩, bankTime_compl hp measurableSet_Iic
    (disjoint_left.2 fun v hv hv' => (show v ≤ _ from hv).not_gt hv'.1), add_zero, first_eq hL hm]

/-- It ends at the position of its last time. -/
theorem last_time {m : ℕ} (hm : (e.out m).isSome) : first γ e s m + bankTotal γ (fieldAt e.out m) s.opp =
    start γ r e s (e.idx m) + beadTime γ e s (e.idx m) (Iic ((e.piece m).b s.opp)) := by
  have hp := (hL.piece m hm).2
  rw [beadTime_upto hL hm ⟨(times hp _).2.1.le, le_rfl⟩, bankTime_all hp measurableSet_Iic fun v hv => hv.2.le, ← add_assoc, first_eq hL hm]

end MoT.S13V
