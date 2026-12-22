import IGBlueprint.Lib.N47_2FinPieStr
import IGBlueprint.Lib.N42_1FinThr
import IGBlueprint.Lib.N4_6TipClass

/-!
# Node 47.2, `PieceStep`: the tip at the lifetime

`ready_of_tip`: at an interior tip, up to the lifetime, the word carried is ready. So a good strand with a finite lifetime ends on the real
line (`tip_real`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin.Pie

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open InteractingSLE.MartChar.RealFlow (rightImg)

/-- **The word at an interior tip.** -/
theorem ready_of_tip {v : Word} {a : Stage} (h : Reg v a) (hv : v.ordered) {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life)
    (hH : a.η t ∈ H) : (a.reword v t).ready := by
  obtain ⟨b, hb, -, hbη, -, -, hbr⟩ := h.exists_fine ht0 ht
  obtain ⟨-, -, -, -, -, -, -, ho⟩ := h.alive ht0 ht
  rw [← hbη t le_rfl] at hH
  have ho' := ho hv
  rw [← hbr] at ho' ⊢
  have hgen : b.generated := hb.good.1
  have hlf : b.life = ⊤ := hb.good.2.1
  have hW : Continuous b.W := hb.good.2.2.1.1
  have hW0 : b.W 0 = 0 := hb.good.2.2.2
  set T : ℝ := t + 1 with hT
  have hlt : ENNReal.ofReal T < b.life := by rw [hlf]; exact ENNReal.ofReal_lt_top
  have htT : (t : ℝ) < T := by rw [hT]; linarith
  set U := InteractingSLE.frozenDrive b.W T with hU
  have hT0 : 0 ≤ T := t.coe_nonneg.trans htT.le
  have hUc : Continuous U := InteractingSLE.continuous_frozenDrive_of_lt hW.continuousOn hlt
  have hU0 : U 0 = 0 := (InteractingSLE.frozenDrive_zero hT0).trans hW0
  have hUt : U t = b.W t := by
    rw [hU, InteractingSLE.frozenDrive_eq ⟨t.coe_nonneg, htT.le⟩, Real.toNNReal_coe]
  have hUW : ∀ r ∈ Icc (0 : ℝ) t, b.toDrive.realDriver r = U r := fun r hr =>
    (InteractingSLE.frozenDrive_eq ⟨hr.1, hr.2.trans htT.le⟩).symm
  have hWc : Continuous b.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hη : InteractingSLE.IsLoewnerTraceLT U T (fun s => b.η s.toNNReal) := hgen.1.isLoewnerTraceLT hlt
  have hη' := InteractingSLE.Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
  have hB := hη.hasBdryLimits hUc hU0 t.coe_nonneg htT
  have htip : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv U t) 0 = b.η t := by
    simpa only [Real.toNNReal_coe] using hη.extendFrom_zero hUc hU0 t.coe_nonneg htT
  have hB' := hη'.hasBdryLimits hUc.neg (by simp [hU0]) t.coe_nonneg htT
  have htip' : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv (-U) t) 0 = InteractingSLE.LP.reflectC (b.η t) := by
    simpa only [Real.toNNReal_coe] using hη'.extendFrom_zero hUc.neg (by simp [hU0]) t.coe_nonneg htT
  have hH' : 0 < (b.η t).im := hH
  refine ready_iff.2 ⟨ho', fun s => ?_⟩
  suffices h0 : (b.reword v t).cum s 0 = 0 by rw [h0]; norm_num
  cases s
  · rw [N4_6TipClass.cum_left_open]
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => ?_
    have h1 := hb.left i t
    rw [hi, InteractingSLE.Sec7.Lemma71B.rightImg_congr hUc.neg t.coe_nonneg (fun r hr => by
      show -b.toDrive.realDriver r = -U r
      rw [hUW r hr])] at h1
    have h2 := (InteractingSLE.Restart.FlowStopIdentLL.real_tip_of_rightImg_eq hUc.neg (by simp [hU0]) t.coe_nonneg hB' htip'
      (x := -v.xL i) (by show _ = -U t; rw [hUt, h1, neg_neg])).1
    have h3 : (b.η t).im = 0 := by
      simpa [InteractingSLE.LP.reflectC, Complex.neg_im, Complex.conj_im] using h2
    exact absurd h3 hH'.ne'
  · rw [N4_6TipClass.cum_right_open]
    refine Finset.sum_eq_zero fun j _ => ite_eq_right fun hj => ?_
    have h1 := hb.right j t
    rw [hj, InteractingSLE.Sec7.Lemma71B.rightImg_congr hUc t.coe_nonneg hUW] at h1
    have h2 := (InteractingSLE.Restart.FlowStopIdentLL.real_tip_of_rightImg_eq hUc hU0 t.coe_nonneg hB htip
      (x := v.xR j) (by rw [hUt, ← h1])).1
    exact absurd h2 hH'.ne'

/-- **A good strand with a finite lifetime ends on the real line.** -/
theorem tip_real {k : ℝ} {v : Word} {a : Stage} (hg : Good k v a) (hv : v.ordered) {T : ℝ≥0} (hT : a.life = T) :
    ∃ s : Side, ∃ x ∈ s.ray, a.η T = (x : ℂ) := by
  have hT0 : 0 < T := by have := hg.ok.pos; rw [hT] at this; exact ENNReal.coe_pos.1 this
  have h1 : a.η T ∉ H := fun h => by
    have h2 := hg.thr (by rw [hT]; exact ENNReal.coe_lt_top)
    rw [hT, ENNReal.toNNReal_coe] at h2
    exact h2 (ready_of_tip hg.ok.reg hv hT0 hT.ge h)
  have h2 : 0 ≤ (a.η T).im := hg.ok.reg.gen.2.1 T hT.ge
  have h3 : (a.η T).im = 0 := le_antisymm (not_lt.1 h1) h2
  have h4 : a.η T = ((a.η T).re : ℂ) := Complex.ext rfl (by rw [h3, Complex.ofReal_im])
  have h5 : (a.η T).re ≠ 0 := fun e => by
    rw [e, Complex.ofReal_zero, ← hg.ok.reg.gen.1.1] at h4
    exact hT0.ne' (hg.ok.reg.inj hT.ge (bot_le : (0 : ℝ≥0∞) ≤ a.life) h4)
  obtain ⟨s, hs⟩ := exists_side h5
  exact ⟨s, _, hs, h4⟩

end IGBlueprint.Lib.N47_2Fin.Pie
