import IGBlueprint.Lib.N62_4ForceCarrier
import IGBlueprint.Lib.N4_6ForwardMarks

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE N4_6TipClass N15_1M N4_1
open N4_6ForwardValue N4_6PostForward N4_6BankAccess N2_8
open InteractingSLE.MartChar.RealFlow

/-- An alive point off the original marks has a centered image off every
restarted mark, provided its centered value is on the same real side. -/
theorem carrier_forward_not_reword_mark {a : Stage} {w : Word}
    (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (h : (w,a)∈forceCarrier) (hTop : a.life=⊤)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {s : Side} {y p : ℝ}
    (hy : y ∈ s.ray) (hym : y ∉ w.marks) (hp' : p ∈ s.ray)
    {u : ℝ → ℂ} (hAlive : QuantumZipper.IsForwardSol a.toDrive.realDriver (y : ℂ) t u)
    (hF : QuantumZipper.fwdMap a.toDrive.realDriver t (y : ℂ) = (p : ℂ))
    (hwo : (a.reword w t).ordered) :
    p ∉ (a.reword w t).marks := by
  let W := a.toDrive.realDriver
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0 = 0 := by simpa [W,Drive.realDriver] using h0
  have hWt : W (t : ℝ) = a.W t := by simp [W,Drive.realDriver]
  have hR (j : Fin w.right.length) : a.toDrive.right w j t=rightImg W (w.xR j) t := by
    have hread := congrFun (forceCarrier_reads h hTop .right j.val j.2) t
    change a.toDrive.right w j t=rightImg (Ito.rpath a.W) (w.xR j) t
    simpa [forceRead,Word.atSide,Side.select,recordRight,Drive.right,Word.xR,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem j.2] using hread
  have hL (i : Fin w.left.length) : a.toDrive.left w i t= -rightImg (-W) (-w.xL i) t := by
    have hread := congrFun (forceCarrier_reads h hTop .left i.val i.2) t
    change a.toDrive.left w i t= -rightImg (fun s=>-Ito.rpath a.W s) (-w.xL i) t
    simpa [forceRead,Word.atSide,Side.select,recordLeft,Drive.left,Word.xL,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.2] using hread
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


end IGBlueprint.Lib.N62_4
