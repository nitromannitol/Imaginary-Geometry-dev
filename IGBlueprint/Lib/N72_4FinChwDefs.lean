import IGBlueprint.Lib.N72_4FinMrgPts
import IGBlueprint.Lib.N65_1FinArmSmp
import IGBlueprint.Lib.N63_1FinMeb
import IGBlueprint.Lib.N7_4FinMKA
import IGBlueprint.Lib.N7_4FinT

/-!
# Node 72.4, part 3 (the chord world): the words

`cw m h = Word.one .left (-m) h`: the word of the chord world, with the mark at `-m` (the text of `ChdStep` has the mark at `m`, which is not ordered for `m = 1`; the repaired
text is `ChdStep'`). `lin k m h ξ`: the word of the line of its field from `ξ < -m`. It is measurable in `ξ`; so is the line `gr k m h ξ F` in `(ξ, F)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (shiftField outL limL limR cum_out)
open IGBlueprint.Lib.N65_1Fin (ArmS.lw)
open IGBlueprint.Lib.N65_1Fin

/-- The word of the chord world. -/
def cw (m h : ℝ) : Word := Word.one .left (-m) h

/-- **Part 3, with the mark at `-m`.** -/
def ChdStep' : Prop := ∀ k h, flowing k → h ∈ Ioo (-2 : ℝ) (k/2-2) → ∀ U, Full k U → ∃ U', Full k U' ∧
  ∀ m, m = 0 ∨ m = 1 → ∀ c F, (Word.one .left (-m) h, c, F) ∈ U' → ChdOk k h m U c F

variable {k m h ξ : ℝ}

theorem cw_left (r : ℝ) : (cw m h).cum .left r = if |-m| ≤ r then h else 0 := by
  show ∑ i : Fin 1, (if |(([(-m, h)] : Marks).get i).1| ≤ r then (([(-m, h)] : Marks).get i).2 else 0) = _
  rw [Fin.sum_univ_one]; rfl

theorem cw_right (r : ℝ) : (cw m h).cum .right r = 0 := by
  show ∑ i : Fin 0, _ = _
  exact Finset.sum_of_isEmpty _

theorem cw_ordered (hm : 0 ≤ m) : (cw m h).ordered := by
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i => i.elim0, fun i => i.elim0⟩
  · rw [Subsingleton.elim (α := Fin 1) i j]
  · have : (cw m h).xL i = -m := by
      rw [Subsingleton.elim (α := Fin 1) i 0]; rfl
    rw [this]; linarith

theorem cw_legal (hm : 0 ≤ m) (h1 : -2 < h) : (cw m h).legal := by
  refine ⟨cw_ordered hm, fun s r _ => ?_⟩
  cases s
  · rw [cw_left]; split_ifs <;> linarith
  · rw [cw_right]; norm_num

theorem cw_marks {y : ℝ} : y ∈ (cw m h).marks ↔ y = 0 ∨ y = -m := by
  rw [N7_1H.mem_marks]
  constructor
  · rintro (h1 | ⟨p, hp, rfl⟩ | ⟨p, hp, -⟩)
    · exact .inl h1
    · right; rw [List.mem_singleton.1 (show p ∈ [(-m, h)] from hp)]
    · exact absurd hp List.not_mem_nil
  · rintro (h1 | h1)
    · exact .inl h1
    · exact .inr (.inl ⟨(-m, h), List.mem_singleton_self _, h1.symm⟩)

theorem cw_far (hm : 0 ≤ m) {y : ℝ} (hy : y < -m) : (cw m h).heights k y = fh k h := by
  show InteractingSLE.forceBoundaryData k _ _ _ _ y = _
  unfold InteractingSLE.forceBoundaryData
  rw [ite_eq_left (show y < 0 by linarith), Finset.sum_filter]
  show -(π / √k) * (1 + ∑ _i : Fin 1, if y < -m then h else 0) = _
  rw [Fin.sum_univ_one, ite_eq_left hy]
  show -(π / √k) * (1 + h) = -(π / √k * (1 + h))
  ring

theorem cw_mid {y : ℝ} (hy : -m ≤ y) (h0 : y < 0) : (cw m h).heights k y = -lam k := by
  show InteractingSLE.forceBoundaryData k _ _ _ _ y = _
  unfold InteractingSLE.forceBoundaryData
  rw [ite_eq_left h0, Finset.sum_filter]
  show -(π / √k) * (1 + ∑ _i : Fin 1, if y < -m then h else 0) = _
  rw [Fin.sum_univ_one, ite_eq_right (not_lt.2 hy)]
  show -(π / √k) * (1 + 0) = -(π / √k)
  ring

theorem cw_pos {y : ℝ} (h0 : 0 ≤ y) : (cw m h).heights k y = lam k := by
  show InteractingSLE.forceBoundaryData k _ _ _ _ y = _
  unfold InteractingSLE.forceBoundaryData
  rw [ite_eq_right (not_lt.2 h0), Finset.sum_filter]
  show π / √k * (1 + ∑ i : Fin 0, _) = _
  rw [Finset.sum_of_isEmpty, add_zero, mul_one]
  rfl

/-- The word is flat beyond the mark. -/
theorem cw_flat (hm : 0 ≤ m) (hξ : ξ < -m) : ArmS.Flat k (cw m h) ξ (-m - ξ) (fh k h) := by
  refine ⟨by linarith, fun y hy => ?_⟩
  have h1 : y < -m := by linarith [(abs_lt.1 hy).2]
  exact ⟨fun h2 => by rcases cw_marks.1 h2 with h2 | h2 <;> linarith, cw_far hm h1⟩

/-- The word of the line from `ξ`. -/
def lin (k m h ξ : ℝ) : Word := ArmS.lw k (cw m h) ξ

theorem lin_ready (hk : 0 < k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) (hξ : ξ < -m) : (lin k m h ξ).ready :=
  N65_1Fin.ArmS.lw_ready hk (cw_flat hm hξ) (fh_lt hk h1 h2)

theorem lin_fla (hk : 0 < k) (hm : 0 ≤ m) (hξ : ξ < -m) : Fla k h (lin k m h ξ) ((fun y => y - ξ) '' Iio (-m)) := by
  rintro _ ⟨y, hy, rfl⟩ h0
  have hy' : y < -m := hy
  have hv := N7_1H.stepsOf_valid k (cw m h)
  have e : (N7_1H.stepsOf k (cw m h)).value =ᶠ[𝓝 (y - ξ + ξ)] fun _ => fh k h := by
    rw [sub_add_cancel]
    filter_upwards [Iio_mem_nhds hy'] with z hz using cw_far hm hz
  refine ⟨fun hq => ?_, ?_⟩
  · rcases (N5_2Fin.word_marks hv k ξ 0 (y - ξ)).1 hq with h3 | h3
    · exact h0 h3
    · exact h3 (by rw [N5_2Fin.limL_eq (nhdsWithin_le_nhds e), N5_2Fin.limR_eq (nhdsWithin_le_nhds e)])
  · refine (N5_2Fin.heights_value hk hv ξ 0 h0 ?_).trans ?_
    · rw [sub_add_cancel]
      exact fun h3 => (show y ≠ 0 by linarith) (by
        rcases cw_marks.1 (N7_1H.coe_marksF (cw m h) ▸ h3 : y ∈ (cw m h).marks) with h4 | h4
        · exact h4
        · exact absurd h4 hy'.ne)
    · rw [sub_add_cancel, zero_mul, add_zero]; exact cw_far hm hy'

/-- The left sums of the line. -/
theorem lin_left (hk : 0 < k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) (hξ : ξ < -m) {r : ℝ} (hr : 0 ≤ r) : -2 < (lin k m h ξ).cum .left r := by
  have e := cum_out hk (N7_1H.stepsOf_valid k (cw m h)) ξ 0 .left hr
  have e2 : outL (N7_1H.stepsOf k (cw m h)).value .left (Side.left.sign * r + ξ) = fh k h :=
    outL_near .left (eventually_of_mem (Iio_mem_nhds (show Side.left.sign * r + ξ < -m by show -1 * r + ξ < -m; linarith)) fun z hz => cw_far hm hz)
  rw [e2] at e
  have h3 := (abs_lt.1 (fh_lt hk h1 h2)).2
  have hl := N9_5Fin.lam_pos hk
  have e' : -1 * lam k * (1 + (lin k m h ξ).cum .left r) = fh k h + 0 * chi k := e
  by_contra hn
  nlinarith [not_lt.1 hn]

/-- The right sums of the line beyond the root. -/
theorem lin_right (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ r + ξ) : (lin k m h ξ).cum .right r = 0 := by
  have e := cum_out hk (N7_1H.stepsOf_valid k (cw m h)) ξ 0 .right hr
  have e2 : outL (N7_1H.stepsOf k (cw m h)).value .right (Side.right.sign * r + ξ) = lam k :=
    outL_r (eventually_of_mem self_mem_nhdsWithin fun z hz => cw_pos (by
      have h3 : Side.right.sign * r + ξ < z := hz
      have h4 : (1:ℝ) * r + ξ < z := h3
      linarith))
  rw [e2] at e
  have hl := N9_5Fin.lam_pos hk
  have e' : 1 * lam k * (1 + (lin k m h ξ).cum .right r) = lam k + 0 * chi k := e
  have : lam k * (lin k m h ξ).cum .right r = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left hl.ne'

/-! ### Measurability in the root -/

/-- The data of the chord world read from `ξ`. -/
def mvd (k m h ξ : ℝ) : Steps := ⟨fun y => (cw m h).heights k (y + ξ), (N7_1H.marksF (cw m h)).map (OrderIso.addRight (-ξ)).toEmbedding⟩

theorem mvd_valid (ξ : ℝ) : (mvd k m h ξ).valid := by
  intro y hy
  have h2 : y + ξ ∉ N7_1H.marksF (cw m h) := fun h2 => hy (Finset.mem_map.2 ⟨y + ξ, h2, by show y + ξ + -ξ = y; ring⟩)
  exact ((continuous_add_const ξ).tendsto y).eventually (N7_1H.stepsOf_valid k (cw m h) (y + ξ) h2)

theorem lin_meas (hk : 0 < k) : Measurable (lin k m h) := by
  have e : lin k m h = fun ξ => (mvd k m h ξ).word k 0 0 := funext fun ξ => (N7_4Fin.word_trans _ _ k ξ).symm
  rw [e]
  refine N63_1Fin.meas_words' hk mvd_valid fun y => ?_
  exact N42_1Fin.measurable_heights (V := fun _ : ℝ => cw m h) measurable_const k (x := fun ξ => y + ξ) (by fun_prop)

/-- The line of the field `F` from `ξ`, seen from its root. -/
def gr (k m h ξ : ℝ) (F : HField) : Curve := N47_2Fin.jointGraph ((k, lin k m h ξ), shiftField ξ F)

theorem gr_meas (hk : 0 < k) : Measurable fun z : ℝ × HField => gr k m h z.1 z.2 :=
  N47_2Fin.Wal.jointGraph_spec.1.comp ((measurable_const.prodMk ((lin_meas hk).comp measurable_fst)).prodMk
    (N7_4FinMK.measurable_shf.comp (measurable_snd.prodMk measurable_fst)))

/-- The sample of the line is measurable. -/
theorem smp_meas (hk : 0 < k) : Measurable fun z : ℝ × HField => (lin k m h z.1, gr k m h z.1 z.2, shiftField z.1 z.2) :=
  ((lin_meas hk).comp measurable_fst).prodMk ((gr_meas hk).prodMk (N7_4FinMK.measurable_shf.comp (measurable_snd.prodMk measurable_fst)))

end IGBlueprint.Lib.N72_4Fin.Mg
