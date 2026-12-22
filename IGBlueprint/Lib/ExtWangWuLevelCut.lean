import IGBlueprint.Lib.ExtWangWuLevelTwo
import IGBlueprint.Lib.N4_6ForwardMarks
import IGBlueprint.Lib.N5_2FinQ
import InteractingSLE.WangWu.ReverseContactBdryLimit
import InteractingSLE.Spec.Restart.RetPlumbProofFinalCollision
import InteractingSLE.Spec.Restart.FCAux79MeanFlow

/-! # The word of a line restarted at an interior time

For a stage `a` of the word `w` at a time `t` with its tip in the open half plane, the restarted
word has no marks strictly between the images `AL < 0 < AR` of the two sides of the origin, except
the origin. Every real point outside `[AL, AR]` is the image of a surviving real point, with the
same marks and heights. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint
open InteractingSLE.MartChar.RealFlow InteractingSLE.WangWu
open QuantumZipper (fwdMap IsForwardSol)

/-- A stage of the word `w` cut at the interior time `t`. -/
structure Cut (w : Word) (a : Stage) (t : ℝ≥0) : Prop where
  cont : Continuous a.W
  zero : a.W 0 = 0
  gen : a.generated
  pos : 0 < t
  lt : (t : ℝ≥0∞) < a.life
  tip : a.η t ∈ H
  imgR : ∀ j, a.toDrive.right w j t = rightImg a.toDrive.realDriver (w.xR j) t
  imgL : ∀ i, a.toDrive.left w i t = -rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) t
  ord : w.ordered
  ord' : (a.reword w t).ordered

namespace Cut

variable {w : Word} {a : Stage} {t : ℝ≥0}

theorem contD (h : Cut w a t) : Continuous a.toDrive.realDriver :=
  h.cont.comp continuous_real_toNNReal

theorem zeroD (h : Cut w a t) : a.toDrive.realDriver 0 = 0 := by
  show a.W (0 : ℝ).toNNReal = 0
  rw [Real.toNNReal_zero, h.zero]

theorem driver_t (a : Stage) (t : ℝ≥0) : a.toDrive.realDriver t = a.W t := by
  show a.W (t : ℝ).toNNReal = a.W t
  rw [Real.toNNReal_coe]

/-- The images of the two sides of the origin. -/
theorem flanks (h : Cut w a t) :
    chartAL a.toDrive.realDriver t < 0 ∧ 0 < chartAR a.toDrive.realDriver t := by
  have hR := InteractingSLE.Restart.RetAux79.rightImg_ne_driver_of_tip_mem_H h.cont h.zero h.gen.1
    h.pos h.lt.le h.tip 0
  have href := InteractingSLE.LP.isGeneratingTrace_reflect h.gen.1
  have hL := InteractingSLE.Restart.RetAux79.rightImg_ne_driver_of_tip_mem_H (W := fun s => -a.W s)
    h.cont.neg (by simp [h.zero]) href h.pos h.lt.le (by
      show 0 < (InteractingSLE.LP.reflectC (a.η t)).im
      have := h.tip
      change 0 < (a.η t).im at this
      simpa only [InteractingSLE.LP.reflectC, Complex.neg_im, Complex.conj_im, neg_neg] using this) 0
  have e := driver_t a t
  constructor
  · refine lt_of_le_of_ne (chartAL_nonpos h.contD t.coe_nonneg) fun h0 => hL ?_
    unfold chartAL at h0
    rw [e] at h0
    show rightImg (fun s => -a.toDrive.realDriver s) 0 t = _
    linarith
  · refine lt_of_le_of_ne (chartAR_nonneg h.contD t.coe_nonneg) fun h0 => hR ?_
    unfold chartAR at h0
    rw [e] at h0
    show rightImg a.toDrive.realDriver 0 t = _
    linarith

theorem xR_eq (h : Cut w a t) (j : Fin (a.reword w t).right.length) :
    (a.reword w t).xR j =
      rightImg a.toDrive.realDriver (w.xR (Fin.cast N15_1M.length_right_rw j)) t - a.W t := by
  rw [N15_1M.xR_rw, h.imgR]

theorem xL_eq (h : Cut w a t) (j : Fin (a.reword w t).left.length) :
    (a.reword w t).xL j = -rightImg (fun s => -a.toDrive.realDriver s)
      (-w.xL (Fin.cast N15_1M.length_left_rw j)) t - a.W t := by
  rw [N15_1M.xL_rw, h.imgL]

theorem AR_le (h : Cut w a t) (j : Fin (a.reword w t).right.length) :
    chartAR a.toDrive.realDriver t ≤ (a.reword w t).xR j := by
  rw [h.xR_eq, chartAR, driver_t]
  have := rightImg_mono_index h.contD t.coe_nonneg (h.ord.2.2.2 (Fin.cast N15_1M.length_right_rw j))
  linarith

theorem le_AL (h : Cut w a t) (j : Fin (a.reword w t).left.length) :
    (a.reword w t).xL j ≤ chartAL a.toDrive.realDriver t := by
  rw [h.xL_eq, chartAL, driver_t]
  have : rightImg (fun s => -a.toDrive.realDriver s) 0 t ≤ rightImg (fun s => -a.toDrive.realDriver s)
      (-w.xL (Fin.cast N15_1M.length_left_rw j)) t :=
    rightImg_mono_index h.contD.neg t.coe_nonneg
      (neg_nonneg.2 (h.ord.2.1 (Fin.cast N15_1M.length_left_rw j)))
  linarith

/-- No marks between the flanks but the origin. -/
theorem notMem_marks (h : Cut w a t) {x : ℝ} (hx : x ≠ 0)
    (h1 : chartAL a.toDrive.realDriver t < x) (h2 : x < chartAR a.toDrive.realDriver t) :
    x ∉ (a.reword w t).marks := by
  rintro (h0 | ⟨j, hj⟩ | ⟨j, hj⟩)
  · exact hx h0
  · exact absurd (hj ▸ h.le_AL j) (not_le.2 h1)
  · exact absurd (hj ▸ h.AR_le j) (not_le.2 h2)

/-- The heights between the flanks. -/
theorem heights_flank (h : Cut w a t) (k : ℝ) {x : ℝ}
    (h1 : chartAL a.toDrive.realDriver t < x) (h2 : x < chartAR a.toDrive.realDriver t) :
    (a.reword w t).heights k x = if x < 0 then -lam k else lam k := by
  unfold Word.heights InteractingSLE.forceBoundaryData
  split_ifs with h0
  · rw [Finset.filter_false_of_mem fun j _ => not_lt.2 ((h.le_AL j).trans h1.le),
      Finset.sum_empty, add_zero, mul_one]
    rfl
  · rw [Finset.filter_false_of_mem fun j _ => not_le.2 (h2.trans_le (h.AR_le j)),
      Finset.sum_empty, add_zero, mul_one]
    rfl

/-- **Real points beyond the flanks are images of surviving points**, on the right. -/
theorem right_point (h : Cut w a t) (k : ℝ) {x : ℝ} (hx : chartAR a.toDrive.realDriver t < x) :
    ∃ y : ℝ, 0 < y ∧ a.toDrive.exposed y t ∧ fwdMap a.toDrive.realDriver t (y : ℂ) = (x : ℂ) ∧
      (x ∈ (a.reword w t).marks ↔ y ∈ w.marks) ∧
      (a.reword w t).heights k x = w.heights k y := by
  have hx0 : 0 < x := h.flanks.2.trans hx
  unfold chartAR at hx
  obtain ⟨y, hy0, hy, hyx⟩ := InteractingSLE.Restart.FCAux79.exists_alive_gImg_eq h.contD
    t.coe_nonneg (M := x + a.toDrive.realDriver t) (by linarith)
  obtain ⟨u, hu, hut⟩ := InteractingSLE.Restart.FCAux79.exists_isForwardSol_of_alive h.contD
    h.zeroD t.coe_nonneg hy
  have hf : fwdMap a.toDrive.realDriver t (y : ℂ) = (x : ℂ) := by
    rw [InteractingSLE.fwdMap_eq_of_isForwardSol h.contD hu ⟨t.coe_nonneg, le_rfl⟩, hut, hyx, add_sub_cancel_right]
  have hiff : ∀ j, (a.reword w t).xR j ≤ x ↔ w.xR (Fin.cast N15_1M.length_right_rw j) ≤ y := by
    intro j
    rw [h.xR_eq, ← driver_t]
    rcases eq_or_ne (w.xR (Fin.cast N15_1M.length_right_rw j)) y with he | he
    · rw [he, rightImg_eq_gImg h.contD t.coe_nonneg hy, hyx]
      simp
    · have := InteractingSLE.Restart.FCAux79.rightImg_le_gImg_iff h.contD t.coe_nonneg hy he
      rw [hyx] at this
      rw [sub_le_iff_le_add, this]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h he⟩
  refine ⟨y, hy0, ⟨u, hu⟩, hf, ?_, ?_⟩
  · constructor
    · rintro (h0 | ⟨j, hj⟩ | ⟨j, hj⟩)
      · exact absurd h0 hx0.ne'
      · exact absurd (hj ▸ h.ord'.2.1 j) (not_le.2 hx0)
      · refine Or.inr (Or.inr ⟨Fin.cast N15_1M.length_right_rw j, ?_⟩)
        rw [h.xR_eq, ← driver_t] at hj
        exact InteractingSLE.Sec7.ColCov.eq_of_rightImg_eq_gImg h.contD t.coe_nonneg hy
          (by rw [hyx]; linarith)
    · rintro (h0 | ⟨j, hj⟩ | ⟨j, hj⟩)
      · exact absurd h0 hy0.ne'
      · exact absurd (hj ▸ h.ord.2.1 j) (not_le.2 hy0)
      · refine Or.inr (Or.inr ⟨Fin.cast N15_1M.length_right_rw.symm j, ?_⟩)
        rw [h.xR_eq, ← driver_t]
        show rightImg _ (w.xR j) t - _ = x
        rw [hj, rightImg_eq_gImg h.contD t.coe_nonneg hy, hyx, add_sub_cancel_right]
  · unfold Word.heights InteractingSLE.forceBoundaryData
    rw [if_neg (not_lt.2 hx0.le), if_neg (not_lt.2 hy0.le), Finset.sum_filter, Finset.sum_filter]
    congr 2
    refine Fintype.sum_equiv (finCongr N15_1M.length_right_rw) _ _ fun j => ?_
    refine if_congr (hiff j) ?_ rfl
    have := congrArg Prod.snd
      (List.get_ofFn (fun i => (a.toDrive.right w i t - a.W t, w.ρR i)) j)
    exact this

/-- **Real points beyond the flanks are images of surviving points**, on the left. -/
theorem left_point (h : Cut w a t) (k : ℝ) {x : ℝ} (hx : x < chartAL a.toDrive.realDriver t) :
    ∃ y : ℝ, y < 0 ∧ a.toDrive.exposed y t ∧ fwdMap a.toDrive.realDriver t (y : ℂ) = (x : ℂ) ∧
      (x ∈ (a.reword w t).marks ↔ y ∈ w.marks) ∧
      (a.reword w t).heights k x = w.heights k y := by
  have hx0 : x < 0 := hx.trans h.flanks.1
  have hDn : Continuous fun s => -a.toDrive.realDriver s := h.contD.neg
  unfold chartAL at hx
  obtain ⟨z, hz0, hz, hzx⟩ := InteractingSLE.Restart.FCAux79.exists_alive_gImg_eq hDn
    t.coe_nonneg (M := -x - a.toDrive.realDriver t) (by linarith)
  obtain ⟨u, hu, -⟩ := InteractingSLE.Restart.FCAux79.exists_isForwardSol_of_alive hDn
    (by simp [h.zeroD]) t.coe_nonneg hz
  obtain ⟨v, hv⟩ := (InteractingSLE.exists_isForwardSol_neg_iff (W := a.toDrive.realDriver)
    (x := -z) (T := t)).1 (by rw [neg_neg]; exact ⟨u, hu⟩)
  have hf : fwdMap a.toDrive.realDriver t ((-z : ℝ) : ℂ) = (x : ℂ) := by
    have h1 := neg_rightImg_neg_sub_eq_re_fwdMap h.contD h.zeroD t.coe_nonneg
      (neg_neg_of_pos hz0) hv
    rw [neg_neg, rightImg_eq_gImg hDn t.coe_nonneg hz, hzx] at h1
    have h2 := InteractingSLE.im_eq_zero_of_isForwardSol_real h.contD hv ⟨t.coe_nonneg, le_rfl⟩
    rw [← InteractingSLE.fwdMap_eq_of_isForwardSol h.contD hv ⟨t.coe_nonneg, le_rfl⟩] at h2
    exact Complex.ext (by rw [← h1, Complex.ofReal_re]; ring) (by rw [h2, Complex.ofReal_im])
  have hiff : ∀ j, x < (a.reword w t).xL j ↔ -z < w.xL (Fin.cast N15_1M.length_left_rw j) := by
    intro j
    rw [h.xL_eq, ← driver_t]
    rcases eq_or_ne (-w.xL (Fin.cast N15_1M.length_left_rw j)) z with he | he
    · rw [he, rightImg_eq_gImg hDn t.coe_nonneg hz, hzx]
      constructor
      · intro h; linarith
      · intro h; linarith
    · have := InteractingSLE.Restart.FCAux79.rightImg_le_gImg_iff hDn t.coe_nonneg hz he
      rw [hzx] at this
      have hne : rightImg (fun s => -a.toDrive.realDriver s)
          (-w.xL (Fin.cast N15_1M.length_left_rw j)) t ≠ -x - a.toDrive.realDriver t := fun h' =>
        he (InteractingSLE.Sec7.ColCov.eq_of_rightImg_eq_gImg hDn t.coe_nonneg hz (h'.trans hzx.symm))
      constructor
      · intro h
        have := this.1 (by linarith)
        linarith
      · intro h
        have := lt_of_le_of_ne (this.2 (by linarith)) hne
        linarith
  refine ⟨-z, neg_neg_of_pos hz0, ⟨v, hv⟩, hf, ?_, ?_⟩
  · constructor
    · rintro (h0 | ⟨j, hj⟩ | ⟨j, hj⟩)
      · exact absurd h0 hx0.ne
      · refine Or.inr (Or.inl ⟨Fin.cast N15_1M.length_left_rw j, ?_⟩)
        rw [h.xL_eq, ← driver_t] at hj
        have := InteractingSLE.Sec7.ColCov.eq_of_rightImg_eq_gImg hDn t.coe_nonneg hz
          (m := -w.xL (Fin.cast N15_1M.length_left_rw j)) (by rw [hzx]; linarith)
        linarith
      · exact absurd (hj ▸ h.ord'.2.2.2 j) (not_le.2 hx0)
    · rintro (h0 | ⟨j, hj⟩ | ⟨j, hj⟩)
      · exact absurd h0 (neg_neg_of_pos hz0).ne
      · refine Or.inr (Or.inl ⟨Fin.cast N15_1M.length_left_rw.symm j, ?_⟩)
        rw [h.xL_eq, ← driver_t]
        show -rightImg _ (-w.xL j) t - _ = x
        rw [hj, neg_neg, rightImg_eq_gImg hDn t.coe_nonneg hz, hzx]
        ring
      · exact absurd (hj ▸ h.ord.2.2.2 j) (not_le.2 (neg_neg_of_pos hz0))
  · unfold Word.heights InteractingSLE.forceBoundaryData
    rw [if_pos hx0, if_pos (neg_neg_of_pos hz0), Finset.sum_filter, Finset.sum_filter]
    congr 2
    refine Fintype.sum_equiv (finCongr N15_1M.length_left_rw) _ _ fun j => ?_
    refine if_congr (hiff j) ?_ rfl
    have := congrArg Prod.snd
      (List.get_ofFn (fun i => (a.toDrive.left w i t - a.W t, w.ρL i)) j)
    exact this

end Cut

end IGBlueprint.Lib.ExtWangWuLevel
