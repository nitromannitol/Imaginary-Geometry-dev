import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N15_1Markov
import InteractingSLE.Spec.Supplement.SB2VrVis
import InteractingSLE.Spec.Restart.FlowStopIdentLLTerminal

/-! The force-word class at an interior tip or a new real record. The
geometric right images at any alive time are read on a finite frozen horizon;
reflection gives the corresponding left images. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6TipClass

open IGBlueprint InteractingSLE IGBlueprint.Lib.N15_1M IGBlueprint.Lib.N4_6
open InteractingSLE.MartChar.RealFlow (rightImg)
open InteractingSLE.Restart.FlowStopIdentLL (real_tip_of_rightImg_eq)

variable {a : Stage} {w : Word} {k : ℝ} {B : ℝ≥0 → ℝ}

/-- The geometric force images, with the generating trace on an intermediate
horizon strictly before the lifetime. -/
theorem exists_tip_data (hg : a.generated)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i => a.toDrive.left w i)
      (fun j => a.toDrive.right w j) B a.life) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    ∃ (T : ℝ) (U : ℝ → ℝ), (t : ℝ) < T ∧ Continuous U ∧ U 0 = 0 ∧ U t = a.W t ∧
      IsLoewnerTraceLT U T (fun s => a.η s.toNNReal) ∧
      (∀ j, a.toDrive.right w j t = rightImg U (w.xR j) t) ∧
      ∀ i, a.toDrive.left w i t = -rightImg (-U) (-w.xL i) t := by
  obtain ⟨T,hT,hTL⟩ := exists_real_btwn_of_lt ht
  let U := frozenDrive a.W T
  refine ⟨T,U,hT,continuous_frozenDrive_of_lt hp.2.2.2.1 hTL,?_,?_,hg.1.isLoewnerTraceLT hTL,
    Sec7.SideHeight.vR_eq_rightImg_frozenDrive hp hTL hT.le,
    Sec7.SideHeight.vL_eq_neg_rightImg_frozenDrive hp hTL hT.le⟩
  · rw [show U 0 = a.W 0 from frozenDrive_zero (t.coe_nonneg.trans hT.le),hp.1]
  · rw [show U t = a.W (t : ℝ).toNNReal from frozenDrive_eq ⟨t.coe_nonneg,hT.le⟩,Real.toNNReal_coe]

/-- A force point colliding with the driver lies on a real tip, on the indicated
side of that tip. This includes zero initial sites. -/
theorem collision_bounds (hg : a.generated)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i => a.toDrive.left w i)
      (fun j => a.toDrive.right w j) B a.life) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    (∀ i, a.toDrive.left w i t = a.W t → (a.η t).im = 0 ∧ (a.η t).re ≤ w.xL i) ∧
    ∀ j, a.toDrive.right w j t = a.W t → (a.η t).im = 0 ∧ w.xR j ≤ (a.η t).re := by
  obtain ⟨T,U,hT,hUc,hU0,hUt,hη,hR,hL⟩ := exists_tip_data hg hp ht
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
theorem right_collision_iff (hg : a.generated)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i => a.toDrive.left w i)
      (fun j => a.toDrive.right w j) B a.life) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hrec : NewRecord a .right t) (j : Fin w.right.length) :
    a.toDrive.right w j t = a.W t ↔ w.xR j ≤ (a.η t).re := by
  obtain ⟨T,U,hT,hUc,hU0,hUt,hη,hR,hL⟩ := exists_tip_data hg hp ht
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
theorem left_collision_iff (hg : a.generated)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i => a.toDrive.left w i)
      (fun j => a.toDrive.right w j) B a.life) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hrec : NewRecord a .left t) (i : Fin w.left.length) :
    a.toDrive.left w i t = a.W t ↔ (a.η t).re ≤ w.xL i := by
  obtain ⟨T,U,hT,hUc,hU0,hUt,hη,hR,hL⟩ := exists_tip_data hg hp ht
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

/-- Cumulative opening weights are the sums at the colliding force sites. -/
theorem cum_left_open (a : Stage) (w : Word) (t : ℝ≥0) :
    (a.reword w t).cum .left 0 = ∑ i : Fin w.left.length, if a.toDrive.left w i t = a.W t then w.ρL i else 0 := by
  classical
  show (∑ i : Fin (a.reword w t).left.length, if |(a.reword w t).xL i| ≤ 0 then (a.reword w t).ρL i else 0) = _
  simp_rw [xL_rw,ρL_rw,abs_nonpos_iff,sub_eq_zero]
  exact Fin.sum_congr' (fun i => if a.toDrive.left w i t = a.W t then w.ρL i else 0) length_left_rw

theorem cum_right_open (a : Stage) (w : Word) (t : ℝ≥0) :
    (a.reword w t).cum .right 0 = ∑ j : Fin w.right.length, if a.toDrive.right w j t = a.W t then w.ρR j else 0 := by
  classical
  show (∑ j : Fin (a.reword w t).right.length, if |(a.reword w t).xR j| ≤ 0 then (a.reword w t).ρR j else 0) = _
  simp_rw [xR_rw,ρR_rw,abs_nonpos_iff,sub_eq_zero]
  exact Fin.sum_congr' (fun j => if a.toDrive.right w j t = a.W t then w.ρR j else 0) length_right_rw

/-- The restarted word at an interior tip lies in the exact interior class. -/
theorem intCl_of_tip {N : Nest} (hg : a.generated)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i => a.toDrive.left w i)
      (fun j => a.toDrive.right w j) B a.life) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hH : a.η t ∈ H) (hu : unobstructed N (a.reword w t)) : IntCl N (a.reword w t) := by
  obtain ⟨hL,hR⟩ := collision_bounds hg hp ht
  refine ⟨ready_reword_of_path hp ht,hu,?_⟩
  intro s
  cases s
  · rw [cum_left_open]
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    intro h
    have hh : 0 < (a.η t).im := hH
    rw [(hL i h).1] at hh
    exact (lt_irrefl 0) hh
  · rw [cum_right_open]
    refine Finset.sum_eq_zero fun j _ => if_neg ?_
    intro h
    have hh : 0 < (a.η t).im := hH
    rw [(hR j h).1] at hh
    exact (lt_irrefl 0) hh

/-- The restarted word at every landing end has exactly the prescribed side
weight and zero opposite weight. -/
theorem cum_of_landingEnd (hw : w.ordered) (hg : a.generated)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i => a.toDrive.left w i)
      (fun j => a.toDrive.right w j) B a.life) {t : ℝ≥0} {s : Side} {v : ℝ}
    (he : a.landingEnd w s v t) : (a.reword w t).cum s 0 = v ∧ (a.reword w t).cum s.opp 0 = 0 := by
  obtain ⟨ht,hr,-,hweight,-⟩ := he
  obtain ⟨hL,hR⟩ := collision_bounds hg hp ht
  cases s
  · have hx : (a.η t).re < 0 := by simpa [Side.ray,Side.sign] using hr.2.1
    constructor
    · rw [cum_left_open,← hweight]
      show (∑ i : Fin w.left.length, if a.toDrive.left w i t = a.W t then w.ρL i else 0) =
        ∑ i : Fin w.left.length, if |w.xL i| ≤ |(a.η t).re| then w.ρL i else 0
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [left_collision_iff hg hp ht hr i,abs_of_nonpos (hw.2.1 i),abs_of_neg hx,neg_le_neg_iff]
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
      simp only [right_collision_iff hg hp ht hr j,abs_of_nonneg (hw.2.2.2 j),abs_of_pos hx]
    · rw [show Side.right.opp = Side.left from rfl,cum_left_open]
      refine Finset.sum_eq_zero fun i _ => if_neg ?_
      intro hi
      exact (not_lt_of_ge ((hL i hi).2.trans (hw.2.1 i))) hx

/-- The restarted word at every landing end has exactly the prescribed side
weight and zero opposite weight. -/
theorem bdCl_of_landingEnd {N : Nest} (hw : w.ordered) (hg : a.generated)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i => a.toDrive.left w i)
      (fun j => a.toDrive.right w j) B a.life) {t : ℝ≥0} {s : Side} {v : ℝ}
    (he : a.landingEnd w s v t) (hu : unobstructed N (a.reword w t)) : BdCl N s v (a.reword w t) := by
  exact ⟨ready_reword_of_path hp he.1,hu,cum_of_landingEnd hw hg hp he⟩

end IGBlueprint.Lib.N4_6TipClass
