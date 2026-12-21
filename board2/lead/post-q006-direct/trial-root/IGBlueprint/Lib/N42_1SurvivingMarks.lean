import IGBlueprint.Lib.N4_1RecordInnovation
import IGBlueprint.Lib.N4_1SurvivingRewordHeights
import InteractingSLE.Spec.Sec2.T2426Cert

/-! A surviving original marked point stays marked in the new word.
Consequently a current unmarked boundary observation has an unmarked
preimage whenever it lies off the newly explored trace. -/

set_option autoImplicit false
noncomputable section

open Set Topology Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1SurvivingMarks

open InteractingSLE QuantumZipper N4_1 Certify2426 MartChar.RealFlow

/-- Exact transport of a labelled force point whose real forward
solution exists through the closed stop. -/
theorem marked_image {q : ℝ} {w : Word} {a : Stage} {β : ℝ≥0 → ℝ}
    (hw : w.ordered) (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) β a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞) ≤ a.life) {x : ℝ} (hx : x ∈ w.marks)
    {u : ℝ → ℂ} (hu : IsForwardSol a.toDrive.realDriver (x:ℂ) T u) :
    (u T).re ∈ (a.reword w T).marks := by
  let W := a.toDrive.realDriver
  have hW := hf.1
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have h0 : W 0=0 := by simpa [W,Drive.realDriver] using hp.1
  have hx0 : x≠0 := ne_zero_of_isForwardSol hp.1 hu
  obtain ⟨hL,hR⟩ := stopped_force_read hp hW (fun i => hf.2.1 _ _) (fun j => hf.2.1 _ _)
    hT hTl hW (fun _ _ => rfl)
  have hmap : fwdMap W T (x:ℂ) = u T := fwdMap_eq_of_isForwardSol hWc hu ⟨T.coe_nonneg,le_rfl⟩
  rw [reword_boundary_marks]
  unfold Word.marks forceJumpSet at hx
  unfold forceJumpSet
  rcases hx with h|⟨i,rfl⟩|⟨j,rfl⟩
  · exact (hx0 h).elim
  · apply Or.inr ∘ Or.inl
    refine ⟨i,?_⟩
    have hr := hL i ⟨bot_le,le_rfl⟩
    change a.toDrive.left w i T = -rightImg (fun r => -W r) (-w.xL i) T at hr
    have hxneg : w.xL i < W 0 := by rw [h0]; exact lt_of_le_of_ne (hw.2.1 i) hx0
    have hpos : (fun r => -W r) 0 < -w.xL i := by dsimp; linarith
    have halive := (exists_isForwardSol_iff_alive hWc.neg hpos).1
      ((Certify2426.exists_isForwardSol_neg_iff (W := W)).1 ⟨u,hu⟩)
    change a.toDrive.left w i T - a.W T = (u T).re
    rw [hr]
    change -rightImg (-W) (-w.xL i) T-a.W T=_
    rw [rightImg_eq_gImg hWc.neg T.coe_nonneg halive,gImg]
    have h := re_fwdMap_eq_neg_cflow hWc hxneg T.coe_nonneg ⟨u,hu⟩
    rw [hmap] at h
    change -((-W) T + cflow (-W) (-w.xL i) T) - a.W T = _
    change (u T).re = -cflow (-W) (-w.xL i) T at h
    simp only [Pi.neg_apply]
    have hWT : W T=a.W T := by simp [W,Drive.realDriver]
    linarith
  · refine Or.inr (Or.inr ⟨j,?_⟩)
    have hr := hR j ⟨bot_le,le_rfl⟩
    change a.toDrive.right w j T = rightImg W (w.xR j) T at hr
    have hxpos : W 0 < w.xR j := by rw [h0]; exact lt_of_le_of_ne (hw.2.2.2 j) hx0.symm
    have halive := (exists_isForwardSol_iff_alive hWc hxpos).1 ⟨u,hu⟩
    change a.toDrive.right w j T - a.W T = (u T).re
    rw [hr,rightImg_eq_gImg hWc T.coe_nonneg halive,gImg]
    have h := re_fwdMap_eq_cflow hWc hxpos T.coe_nonneg ⟨u,hu⟩
    rw [hmap] at h
    change W T + cflow W (w.xR j) T - a.W T = _
    have hWT : W T=a.W T := by simp [W,Drive.realDriver]
    linarith

end IGBlueprint.Lib.N42_1SurvivingMarks

#print axioms IGBlueprint.Lib.N42_1SurvivingMarks.marked_image
