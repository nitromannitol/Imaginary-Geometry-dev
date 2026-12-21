import IGBlueprint.Lib.N4_1RecordInnovation
import IGBlueprint.Lib.N4_1ClosedStageForce
import IGBlueprint.Lib.N4_6Zip
import InteractingSLE.Spec.Supplement.GB7aCmpPath
import InteractingSLE.Spec.Supplement.GB6LifeBase
import InteractingSLE.Spec.Restart.RetAux79Zone
import InteractingSLE.Spec.Sec7.SideHeightGeom

/-! New visible banks carry no nonzero cumulative weight at the launch
angle, also at a finite natural threshold. The retained zero labels are
important because they identify the two exact edges of the closed hull. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1NewBank

open InteractingSLE QuantumZipper MartChar.RealFlow
open IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N15_1M

/-- A nonzero point that has a forward solution through a closed stop
cannot have been visited by the trace up to that stop. -/
theorem alive_off_track {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) {T : ℝ≥0} (hTl : (T:ℝ≥0∞) ≤ a.life)
    {p : ℂ} (hp : p ≠ 0) {u : ℝ → ℂ}
    (hu : IsForwardSol a.toDrive.realDriver p T u) : p ∉ a.track T := by
  rintro ⟨s,hs,hp'⟩
  have hs0 : 0 < s := by
    by_contra! he
    have hs' : s=0 := le_antisymm he bot_le
    exact hp (hp'.symm.trans (hs' ▸ hg.1.1))
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W,Drive.realDriver] using h0
  have hsl : (s:ℝ≥0∞) ≤ a.life := (ENNReal.coe_le_coe.2 hs.2).trans hTl
  have hη := GB7a.isLoewnerTraceLT_of_agree hg.1 hsl (U := W) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (s:ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hsl
  have htip := TraceClose.tendsto_fwdMapInv_tip_of_isLoewnerTraceLT hη hWc hW0
    (NNReal.coe_pos.2 hs0) hηc
  rw [Real.toNNReal_coe,hp'] at htip
  exact Supp8.GB6.not_isForwardSol_of_tip hWc hW0 s.coe_nonneg htip
    ⟨hu.1.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 hs.2)),
      fun r hr => hu.2 r ⟨hr.1,hr.2.trans (NNReal.coe_le_coe.2 hs.2)⟩⟩

/-- Boundary coordinates strictly beyond the right edge are images of
alive real points. -/
theorem right_edge_off {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0=0) {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞) ≤ a.life)
    {x : ℝ} (hx : rightImg a.toDrive.realDriver 0 T-a.W T < x) :
    extendFrom H (a.unzip T) (x:ℂ) ∉ a.track T := by
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W,Drive.realDriver] using h0
  have hWT : W T=a.W T := by simp [W,Drive.realDriver]
  have hη := GB7a.isLoewnerTraceLT_of_agree hg.1 hTl (U := W) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T:ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl
  have hb := TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc hW0 (NNReal.coe_pos.2 hT) hηc
  obtain ⟨y,hy,hAlive,hgImg⟩ := Restart.RetAux79.exists_alive_gImg_eq hWc T.coe_nonneg
    (M := x+W T) (by rw [hWT]; linarith)
  have hsol := WangWu.isForwardSol_of_alive hWc hAlive
  have he := Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hb hWc hW0 T.coe_nonneg
    (show (y:ℂ) ∈ Hbar by simp [Hbar]) hsol
  have he' : (cflow W y T:ℂ) = (x:ℂ) := by
    apply congrArg Complex.ofReal
    unfold gImg at hgImg
    linarith
  rw [he'] at he
  change extendFrom H (a.unzip T) (x:ℂ) = (y:ℂ) at he
  rw [he]
  exact alive_off_track hg hW h0 hTl (Complex.ofReal_ne_zero.2 hy.ne') hsol

/-- Boundary coordinates strictly beyond the left edge are images of
alive real points. -/
theorem left_edge_off {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0=0) {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞) ≤ a.life)
    {x : ℝ} (hx : x < -rightImg (fun r => -a.toDrive.realDriver r) 0 T-a.W T) :
    extendFrom H (a.unzip T) (x:ℂ) ∉ a.track T := by
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W,Drive.realDriver] using h0
  have hWT : W T=a.W T := by simp [W,Drive.realDriver]
  have hη := GB7a.isLoewnerTraceLT_of_agree hg.1 hTl (U := W) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T:ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl
  have hb := TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc hW0 (NNReal.coe_pos.2 hT) hηc
  obtain ⟨y,hy,hAlive,hgImg⟩ := Restart.RetAux79.exists_alive_gImg_eq hWc.neg T.coe_nonneg
    (M := -x-W T) (by
      change rightImg (fun r => -W r) 0 T < -x-W T
      rw [hWT]
      change x < -rightImg (fun r => -W r) 0 T-a.W T at hx
      linarith)
  have hsol := WangWu.isForwardSol_neg_of_alive hWc hAlive
  have he := Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hb hWc hW0 T.coe_nonneg
    (show -(y:ℂ) ∈ Hbar by simp [Hbar]) hsol
  have he' : -(cflow (fun r => -W r) y T:ℂ) = (x:ℂ) := by
    rw [← Complex.ofReal_neg]
    apply congrArg Complex.ofReal
    unfold gImg at hgImg
    change -W T + cflow (fun r => -W r) y T = -x-W T at hgImg
    linarith
  rw [he'] at he
  change extendFrom H (a.unzip T) (x:ℂ) = -(y:ℂ) at he
  rw [he]
  exact alive_off_track hg hW h0 hTl (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hy.ne')) hsol

/-- The reworded cumulatives at every non-marked chart point mapping onto
the newly explored trace are zero. The original word retains both zero
labels, as in `SwitchState.turn`. -/
theorem new_bank_zero {a : Stage} {w : Word} {k : ℝ} {b : ℝ≥0 → ℝ}
    (hw : w.ordered) (hg : a.generated) (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) b a.life)
    (hLzero : ∃ i, w.xL i=0) (hRzero : ∃ j, w.xR j=0)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞) ≤ a.life) {s : Side} {x : ℝ}
    (hx : x ∈ s.ray) (hm : x ∉ (a.reword w T).sites s)
    (hbank : extendFrom H (a.unzip T) (x:ℂ) ∈ a.track T) :
    (a.reword w T).cum s |x| = 0 := by
  let W := a.toDrive.realDriver
  have hW := hf.1
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  obtain ⟨hL,hR⟩ := stopped_force_read hp hW (fun i => hf.2.1 _ _) (fun j => hf.2.1 _ _)
    hT hTl hW (fun _ _ => rfl)
  have hord := (terminal_force_order hf hp hT hTl).1
  have hmarksL (i : Fin (a.reword w T).left.length) : (a.reword w T).xL i ∈ (a.reword w T).sites .left :=
    ⟨(a.reword w T).ρL i,by change (a.reword w T).left.get i ∈ (a.reword w T).left; exact List.get_mem _ _⟩
  have hmarksR (i : Fin (a.reword w T).right.length) : (a.reword w T).xR i ∈ (a.reword w T).sites .right :=
    ⟨(a.reword w T).ρR i,by change (a.reword w T).right.get i ∈ (a.reword w T).right; exact List.get_mem _ _⟩
  cases s with
  | left =>
    have hx' : x < 0 := by simpa [Side.ray,Side.sign] using hx
    obtain ⟨i,hi⟩ := hLzero
    have hpos := hL i ⟨bot_le,le_rfl⟩
    change a.toDrive.left w i T = -rightImg (fun r => -W r) (-w.xL i) T at hpos
    rw [hi,neg_zero] at hpos
    let j : Fin (a.reword w T).left.length := Fin.cast length_left_rw.symm i
    have hpos' : (a.reword w T).xL j = -rightImg (fun r => -W r) 0 T - a.W T := by
      rw [xL_rw]; simpa [j] using congrArg (fun r => r-a.W T) hpos
    have hle : -rightImg (fun r => -W r) 0 T-a.W T ≤ x :=
      le_of_not_gt fun he => left_edge_off hg hW hp.1 hT hTl he hbank
    have hlt : -rightImg (fun r => -W r) 0 T-a.W T < x :=
      lt_of_le_of_ne hle fun he => hm (hpos'.trans he ▸ hmarksL j)
    change (∑ i : Fin (a.reword w T).left.length, if |(a.reword w T).xL i| ≤ |x| then
      (a.reword w T).ρL i else 0) = 0
    refine Finset.sum_eq_zero fun j _ => if_neg ?_
    rw [abs_of_nonpos (hord.2.1 j),abs_of_neg hx']
    have hposj := hL (Fin.cast length_left_rw j) ⟨bot_le,le_rfl⟩
    change a.toDrive.left w (Fin.cast length_left_rw j) T =
      -rightImg (fun r => -W r) (-w.xL (Fin.cast length_left_rw j)) T at hposj
    rw [xL_rw,hposj]
    have hmono := rightImg_mono_index hWc.neg T.coe_nonneg (neg_nonneg.2 (hw.2.1 (Fin.cast length_left_rw j)))
    change rightImg (fun r => -W r) 0 T ≤ rightImg (fun r => -W r) (-w.xL (Fin.cast length_left_rw j)) T at hmono
    linarith
  | right =>
    have hx' : 0 < x := by simpa [Side.ray,Side.sign] using hx
    obtain ⟨i,hi⟩ := hRzero
    have hpos := hR i ⟨bot_le,le_rfl⟩
    change a.toDrive.right w i T = rightImg W (w.xR i) T at hpos
    rw [hi] at hpos
    let j : Fin (a.reword w T).right.length := Fin.cast length_right_rw.symm i
    have hpos' : (a.reword w T).xR j = rightImg W 0 T-a.W T := by
      rw [xR_rw]; simpa [j] using congrArg (fun r => r-a.W T) hpos
    have hle : x ≤ rightImg W 0 T-a.W T :=
      le_of_not_gt fun he => right_edge_off hg hW hp.1 hT hTl he hbank
    have hlt : x < rightImg W 0 T-a.W T :=
      lt_of_le_of_ne hle fun he => hm ((hpos'.trans he.symm) ▸ hmarksR j)
    change (∑ i : Fin (a.reword w T).right.length, if |(a.reword w T).xR i| ≤ |x| then
      (a.reword w T).ρR i else 0) = 0
    refine Finset.sum_eq_zero fun j _ => if_neg ?_
    rw [abs_of_nonneg (hord.2.2.2 j),abs_of_pos hx',xR_rw]
    have hposj := hR (Fin.cast length_right_rw j) ⟨bot_le,le_rfl⟩
    change a.toDrive.right w (Fin.cast length_right_rw j) T =
      rightImg W (w.xR (Fin.cast length_right_rw j)) T at hposj
    rw [hposj]
    have hmono := rightImg_mono_index hWc T.coe_nonneg (hw.2.2.2 (Fin.cast length_right_rw j))
    linarith

end IGBlueprint.Lib.N42_1NewBank

#print axioms IGBlueprint.Lib.N42_1NewBank.alive_off_track
#print axioms IGBlueprint.Lib.N42_1NewBank.right_edge_off
#print axioms IGBlueprint.Lib.N42_1NewBank.left_edge_off
#print axioms IGBlueprint.Lib.N42_1NewBank.new_bank_zero
