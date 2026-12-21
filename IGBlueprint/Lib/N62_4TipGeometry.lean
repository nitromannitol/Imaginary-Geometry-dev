import IGBlueprint.Lib.N62_4ForceCarrier
import IGBlueprint.Lib.N4_6TipClass

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4

open InteractingSLE N15_1M N4_6 N4_6TipClass N4_1
open InteractingSLE.MartChar.RealFlow (rightImg)
open InteractingSLE.Restart.FlowStopIdentLL (real_tip_of_rightImg_eq)
open InteractingSLE.Sec7.Lemma71B
variable {a : Stage} {w : Word}

/-- The geometric force carrier supplies the same finite-horizon
tip data as the actual integrated evolution. -/
theorem carrier_tip_data (hg : a.generated)
    (h : (w,a)∈forceCarrier) (hTop : a.life=⊤) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    ∃ (T : ℝ) (U : ℝ → ℝ), (t : ℝ) < T ∧ Continuous U ∧ U 0 = 0 ∧ U t = a.W t ∧
      IsLoewnerTraceLT U T (fun s => a.η s.toNNReal) ∧
      (∀ j, a.toDrive.right w j t = rightImg U (w.xR j) t) ∧
      ∀ i, a.toDrive.left w i t = -rightImg (-U) (-w.xL i) t := by
  obtain ⟨T,hT,hTL⟩ := exists_real_btwn_of_lt ht
  let U := frozenDrive a.W T
  have hW := h.1.1.1.1
  have hW0 := h.1.1.2.1
  have hUc := continuous_frozenDrive_of_lt hW.continuousOn hTL
  have hEq : EqOn (Ito.rpath a.W) U (Icc 0 (t:ℝ)) := fun s hs=>
    (frozenDrive_eq ⟨hs.1,hs.2.trans hT.le⟩).symm
  refine ⟨T,U,hT,hUc,?_,?_,hg.1.isLoewnerTraceLT hTL,?_,?_⟩
  · rw [show U 0=a.W 0 from frozenDrive_zero (t.coe_nonneg.trans hT.le),hW0]
  · rw [show U t=a.W (t:ℝ).toNNReal from frozenDrive_eq ⟨t.coe_nonneg,hT.le⟩,Real.toNNReal_coe]
  · intro j
    have hR := congrFun (forceCarrier_reads h hTop .right j.val j.2) t
    change a.toDrive.right w j t=recordRight _ a.W t at hR
    change a.toDrive.right w j t=recordRight (w.right.getD j.val (0,0)).1 a.W t at hR
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem j.2] at hR
    rw [hR]
    exact rightImg_congr hUc t.coe_nonneg hEq _
  · intro i
    have hL := congrFun (forceCarrier_reads h hTop .left i.val i.2) t
    change a.toDrive.left w i t=recordLeft _ a.W t at hL
    change a.toDrive.left w i t=recordLeft (w.left.getD i.val (0,0)).1 a.W t at hL
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.2] at hL
    rw [hL]
    change -rightImg (fun s=>-Ito.rpath a.W s) (-w.xL i) t= -rightImg (-U) (-w.xL i) t
    congr 1
    exact rightImg_congr hUc.neg t.coe_nonneg (fun s hs=>congrArg Neg.neg (hEq hs)) _

/-- A force point colliding with the driver lies on a real tip, on the indicated
side of that tip. This includes zero initial sites. -/
theorem carrier_collision_bounds (hg : a.generated)
    (h : (w,a)∈forceCarrier) (hTop : a.life=⊤) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    (∀ i, a.toDrive.left w i t = a.W t → (a.η t).im = 0 ∧ (a.η t).re ≤ w.xL i) ∧
    ∀ j, a.toDrive.right w j t = a.W t → (a.η t).im = 0 ∧ w.xR j ≤ (a.η t).re := by
  obtain ⟨T,U,hT,hUc,hU0,hUt,hη,hR,hL⟩ := carrier_tip_data hg h hTop ht
  have hη' := Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
  have hB := hη.hasBdryLimits hUc hU0 t.coe_nonneg hT
  have htip : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv U t) 0 = a.η t := by
    simpa only [Real.toNNReal_coe] using hη.extendFrom_zero hUc hU0 t.coe_nonneg hT
  have hB' := hη'.hasBdryLimits hUc.neg (by simp [hU0]) t.coe_nonneg hT
  have htip' : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv (-U) t) 0 = LP.reflectC (a.η t) := by
    simpa only [Real.toNNReal_coe] using hη'.extendFrom_zero hUc.neg (by simp [hU0]) t.coe_nonneg hT
  constructor
  · intro i hi
    have h : rightImg (-U) (-w.xL i) t = (-U) t := by
      change rightImg (-U) (-w.xL i) t = -U t
      rw [hUt]
      linarith [hL i]
    have hh := real_tip_of_rightImg_eq hUc.neg (by simp [hU0]) t.coe_nonneg hB' htip' h
    simpa [LP.reflectC,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im] using hh
  · intro j hj
    exact real_tip_of_rightImg_eq hUc hU0 t.coe_nonneg hB htip (by rw [← hR j,hj,hUt])

/-- At a new right record, exactly the initial right marks up to the tip collide. -/
theorem carrier_right_collision_iff (hg : a.generated)
    (h : (w,a)∈forceCarrier) (hTop : a.life=⊤) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hrec : NewRecord a .right t) (j : Fin w.right.length) :
    a.toDrive.right w j t = a.W t ↔ w.xR j ≤ (a.η t).re := by
  obtain ⟨T,U,hT,hUc,hU0,hUt,hη,hR,hL⟩ := carrier_tip_data hg h hTop ht
  have hx : 0 < (a.η t).re := by simpa [Side.ray,Side.sign] using hrec.2.1
  have ht0 : t ≠ 0 := fun h => by rw [h,hg.1.1] at hx; simpa using hx
  have htr : 0 < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
  have htip : a.η t = ((a.η t).re : ℂ) := eq_ofReal_re_of_im_eq_zero hrec.1
  have hmin : ∀ r ∈ Ico 0 (t : ℝ), a.η r.toNNReal ≠ ((a.η t).re : ℂ) := by
    intro r hr hh
    have hrt : r.toNNReal < t := by rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hr.1]; exact hr.2
    have he := hrec.2.2 _ hrt (by rw [hh,Complex.ofReal_im])
    rw [hh,Complex.ofReal_re] at he
    simpa [Side.sign] using he
  rw [hR j,← hUt]
  exact Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hUc hU0 hη htr hT hx
    (by simpa only [Real.toNNReal_coe] using htip) hmin _

/-- At a new left record, exactly the initial left marks from the tip up to zero
collide, obtained by reflecting the generating trace. -/
theorem carrier_left_collision_iff (hg : a.generated)
    (h : (w,a)∈forceCarrier) (hTop : a.life=⊤) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hrec : NewRecord a .left t) (i : Fin w.left.length) :
    a.toDrive.left w i t = a.W t ↔ (a.η t).re ≤ w.xL i := by
  obtain ⟨T,U,hT,hUc,hU0,hUt,hη,hR,hL⟩ := carrier_tip_data hg h hTop ht
  have hx : 0 < -(a.η t).re := by simpa [Side.ray,Side.sign] using hrec.2.1
  have ht0 : t ≠ 0 := fun h => by rw [h,hg.1.1] at hx; simpa using hx
  have htr : 0 < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
  have hη' := Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
  have htip : LP.reflectC (a.η t) = ((-(a.η t).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [LP.reflectC,hrec.1]
  have hmin : ∀ r ∈ Ico 0 (t : ℝ), LP.reflectC (a.η r.toNNReal) ≠ ((-(a.η t).re : ℝ) : ℂ) := by
    intro r hr hh
    have hrt : r.toNNReal < t := by rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hr.1]; exact hr.2
    have hin := congrArg Complex.im hh
    have hre := congrArg Complex.re hh
    simp [LP.reflectC] at hin hre
    have he := hrec.2.2 _ hrt hin
    simp [Side.sign,hre] at he
  have h := Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hUc.neg (by simp [hU0]) hη' htr hT hx
    (by simpa only [Real.toNNReal_coe] using htip) hmin (-w.xL i)
  rw [hL i,← hUt,neg_eq_iff_eq_neg]
  simpa using h

/-- The restarted word at every landing end has exactly the prescribed side
weight and zero opposite weight. -/
theorem carrier_cum_of_landingEnd (hw : w.ordered) (hg : a.generated)
    (h : (w,a)∈forceCarrier) (hTop : a.life=⊤) {t : ℝ≥0} {s : Side} {v : ℝ}
    (he : a.landingEnd w s v t) : (a.reword w t).cum s 0 = v ∧ (a.reword w t).cum s.opp 0 = 0 := by
  obtain ⟨ht,hr,-,hweight,-⟩ := he
  obtain ⟨hL,hR⟩ := carrier_collision_bounds hg h hTop ht
  cases s
  · have hx : (a.η t).re < 0 := by simpa [Side.ray,Side.sign] using hr.2.1
    constructor
    · rw [cum_left_open,← hweight]
      show (∑ i : Fin w.left.length, if a.toDrive.left w i t = a.W t then w.ρL i else 0) =
        ∑ i : Fin w.left.length, if |w.xL i| ≤ |(a.η t).re| then w.ρL i else 0
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [carrier_left_collision_iff hg h hTop ht hr i,abs_of_nonpos (hw.2.1 i),abs_of_neg hx,neg_le_neg_iff]
    · rw [show Side.left.opp = Side.right from rfl,cum_right_open]
      refine Finset.sum_eq_zero fun j _ => if_neg ?_
      intro hj
      exact (not_lt_of_ge ((hw.2.2.2 j).trans (hR j hj).2)) hx
  · have hx : 0 < (a.η t).re := by simpa [Side.ray,Side.sign] using hr.2.1
    constructor
    · rw [cum_right_open,← hweight]
      show (∑ j : Fin w.right.length, if a.toDrive.right w j t = a.W t then w.ρR j else 0) =
        ∑ j : Fin w.right.length, if |w.xR j| ≤ |(a.η t).re| then w.ρR j else 0
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [carrier_right_collision_iff hg h hTop ht hr j,abs_of_nonneg (hw.2.2.2 j),abs_of_pos hx]
    · rw [show Side.right.opp = Side.left from rfl,cum_left_open]
      refine Finset.sum_eq_zero fun i _ => if_neg ?_
      intro hi
      exact (not_lt_of_ge ((hL i hi).2.trans (hw.2.1 i))) hx


end IGBlueprint.Lib.N62_4
