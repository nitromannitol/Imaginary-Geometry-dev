import IGBlueprint.Lib.N4_6ForwardValue
import IGBlueprint.Lib.N4_6TipClass
import InteractingSLE.Spec.Sec7.ColCovIncoming
import InteractingSLE.Spec.Sec7.PocketMartLife
import InteractingSLE.WangWu.ImgChartConstIdent

/-! Genuine untouched forward bank points stay off the restarted force marks.
The real force-flow equality at an alive point identifies its unique initial
mark coordinate. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_6ForwardMarks

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6TipClass IGBlueprint.Lib.N15_1M
open IGBlueprint.Lib.N4_6ForwardValue IGBlueprint.Lib.N4_6PostForward IGBlueprint.Lib.N4_6BankAccess
open IGBlueprint.Lib.N2_8 InteractingSLE.MartChar.RealFlow

/-- Read the actual centered force images from the original driver at an
alive time. The frozen-horizon formula has the same real flow through that
time. -/
theorem force_images_actual {a : Stage} {w : Word} {k : ℝ} {B : ℝ≥0 → ℝ}
    (hW : Continuous a.W)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i => a.toDrive.left w i)
      (fun j => a.toDrive.right w j) B a.life)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    (∀ j, a.toDrive.right w j t = rightImg a.toDrive.realDriver (w.xR j) t) ∧
    (∀ i, a.toDrive.left w i t = -rightImg (-a.toDrive.realDriver) (-w.xL i) t) := by
  obtain ⟨T,hT,hTL⟩ := exists_real_btwn_of_lt ht
  let U := frozenDrive a.W T
  let W := a.toDrive.realDriver
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have he : EqOn U W (Icc (0 : ℝ) t) := by
    intro r hr
    exact frozenDrive_eq ⟨hr.1,hr.2.trans hT.le⟩
  have hR := Sec7.SideHeight.vR_eq_rightImg_frozenDrive hp hTL hT.le
  have hL := Sec7.SideHeight.vL_eq_neg_rightImg_frozenDrive hp hTL hT.le
  refine ⟨fun j => ?_,fun i => ?_⟩
  · rw [hR j]
    exact Sec7.Lemma71B.rightImg_congr hW' t.coe_nonneg he _
  · rw [hL i]
    congr 1
    exact Sec7.Lemma71B.rightImg_congr hW'.neg t.coe_nonneg (fun r hr => congrArg Neg.neg (he hr)) _

/-- An alive point off the original marks has a centered image off every
restarted mark, provided its centered value is on the same real side. -/
theorem forward_not_reword_mark {a : Stage} {w : Word} {k : ℝ} {B : ℝ≥0 → ℝ}
    (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i => a.toDrive.left w i)
      (fun j => a.toDrive.right w j) B a.life)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {s : Side} {y p : ℝ}
    (hy : y ∈ s.ray) (hym : y ∉ w.marks) (hp' : p ∈ s.ray)
    {u : ℝ → ℂ} (hAlive : QuantumZipper.IsForwardSol a.toDrive.realDriver (y : ℂ) t u)
    (hF : QuantumZipper.fwdMap a.toDrive.realDriver t (y : ℂ) = (p : ℂ)) :
    p ∉ (a.reword w t).marks := by
  let W := a.toDrive.realDriver
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0 = 0 := by simpa [W,Drive.realDriver] using h0
  have hWt : W (t : ℝ) = a.W t := by simp [W,Drive.realDriver]
  obtain ⟨hR,hL⟩ := force_images_actual hW hp ht
  have hwo := (ready_reword_of_path hp ht).1
  have hpr := congrArg Complex.re hF
  change (QuantumZipper.fwdMap W t (y : ℂ)).re = p at hpr
  intro hm
  change p ∈ insert 0 (range (a.reword w t).xL ∪ range (a.reword w t).xR) at hm
  rcases hm with hp0 | (⟨i,hi⟩ | ⟨j,hj⟩)
  · have he : p = 0 := hp0
    rw [he] at hp'
    change 0 < s.sign * (0 : ℝ) at hp'
    simp at hp'
  · cases s with
    | right =>
      have hpos : 0 < p := by simpa [Side.ray,Side.sign] using hp'
      rw [← hi] at hpos
      exact (not_lt_of_ge (hwo.2.1 i)) hpos
    | left =>
      have hyneg : y < 0 := by simpa [Side.ray,Side.sign] using hy
      have hflow := WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hW' hW0 t.coe_nonneg hyneg hAlive
      rw [hpr] at hflow
      obtain ⟨u',hu'⟩ := (LP.exists_isForwardSol_neg_iff (W := W) (z := (y : ℂ)) (T := (t : ℝ))).2 ⟨u,hAlive⟩
      have hal : Alive (-W) (-y) t := ⟨_,WangWu.isPosSol_of_isForwardSol hW'.neg (by simp [hW0]) (neg_pos.2 hyneg) (by simpa [LP.reflectC] using hu')⟩
      rw [xL_rw,hL] at hi
      have him : rightImg (-W) (-w.xL (Fin.cast length_left_rw i)) t = gImg (-W) (-y) t := by
        rw [← rightImg_eq_gImg hW'.neg t.coe_nonneg hal]
        change -rightImg (-W) (-w.xL (Fin.cast length_left_rw i)) t - a.W t = p at hi
        change -rightImg (-W) (-y) t - W t = p at hflow
        rw [hWt] at hflow
        linarith
      have he := Sec7.ColCov.eq_of_rightImg_eq_gImg hW'.neg t.coe_nonneg hal him
      apply hym
      exact Or.inr (Or.inl ⟨Fin.cast length_left_rw i,neg_injective he⟩)
  · cases s with
    | left =>
      have hneg : p < 0 := by simpa [Side.ray,Side.sign] using hp'
      rw [← hj] at hneg
      exact (not_lt_of_ge (hwo.2.2.2 j)) hneg
    | right =>
      have hypos : 0 < y := by simpa [Side.ray,Side.sign] using hy
      have hflow := WangWu.rightImg_sub_eq_re_fwdMap hW' hW0 t.coe_nonneg hypos hAlive
      rw [hpr] at hflow
      have hal : Alive W y t := ⟨_,WangWu.isPosSol_of_isForwardSol hW' hW0 hypos hAlive⟩
      rw [xR_rw,hR] at hj
      have him : rightImg W (w.xR (Fin.cast length_right_rw j)) t = gImg W y t := by
        rw [← rightImg_eq_gImg hW' t.coe_nonneg hal]
        change rightImg W (w.xR (Fin.cast length_right_rw j)) t - a.W t = p at hj
        change rightImg W y t - W t = p at hflow
        rw [hWt] at hflow
        linarith
      have he := Sec7.ColCov.eq_of_rightImg_eq_gImg hW' t.coe_nonneg hal him
      exact hym (Or.inr (Or.inr ⟨Fin.cast length_right_rw j,he⟩))

/-- The actual forward-bank values are free of all nonzero restarted sites. -/
theorem forward_bank_not_mark {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r) {a : Stage}
    (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {k : ℝ} {B : ℝ≥0 → ℝ} (hp : IsIntegratedSLEPath k A.w.xL A.w.xR A.w.ρL A.w.ρR
      a.W (fun i => a.toDrive.left A.w i) (fun j => a.toDrive.right A.w j) B a.life)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    (hrec : NewRecord a s t) (hcontact : pt (a.η t) = A.f (realPt x)) :
    ∀ y ∈ forward C s x, ∃ p ∈ s.ray, postForward A a t y = (p : ℂ) ∧ p ∉ (a.reword A.w t).marks := by
  obtain ⟨p,-,hpval⟩ := exists_forward_value hC hA hx hg hW h0 ht0 ht hrec hcontact
  obtain ⟨q,-,hq⟩ := exists_bank_access_live hC hA hx hg hW h0 ht0 ht hrec hcontact
  intro y hy
  obtain ⟨z,hz,hze,hzm,-⟩ := hA.2.2.2.2.2.2.2.2 y hy.1
  have hcoord : localCoord A.f (y : ℂ) = (z : ℂ) := by change value (A.f (realPt y)) = _; rw [hze]; rfl
  obtain ⟨u,hu⟩ := (hq y hy).2.2.2
  rw [hcoord] at hu
  obtain ⟨hps,hpv,-⟩ := hpval y hy
  have hf : QuantumZipper.fwdMap a.toDrive.realDriver t (z : ℂ) = (p y : ℂ) := by
    simpa [postForward,Function.comp_apply,hcoord] using hpv
  exact ⟨p y,hps,hpv,forward_not_reword_mark hW h0 hp ht hz hzm hps hu hf⟩

end IGBlueprint.Lib.N4_6ForwardMarks
