import IGBlueprint.Lib.N3_2ZhanCorrectionAxis
import IGBlueprint.Lib.N3_2ZhanDrift

set_option autoImplicit false
noncomputable section
open Set
namespace IGBlueprint.Lib.N3_2

/-- The exact tilted coordinate drift after mapping out the
opposite frozen trace. The finite remote target contributes its
conformal charge, and the two remaining seed terms have the
intermediate hypergeometric ratio. -/
theorem intermediate_image_drift {k ρ A B C O A1 A2 X Y : ℝ}
    (hA1 : A1≠0) (hAB : A≠B) (hAC : A≠C) (hAO : A≠O) :
    let R := intermediateCross A B C O
    let l := ρ/X+(k-6-ρ)/Y
    let q := intermediateCorrection k ρ R A1 A2 (A-O) (A-B) (A-C) X Y
    (A1*(l+q)+(k/2-3)*A2)/A1^2 =
      (k-6)/(A-O)+intermediateG k ρ R*(1/(A-B)-1/(A-C)) := by
  intro R l q
  unfold l q intermediateCorrection
  field_simp [hA1,sub_ne_zero.2 hAB,sub_ne_zero.2 hAC,sub_ne_zero.2 hAO]
  ring

/-- At the second physical target, the real Möbius chart sends the
target to infinity. Its two new positive force gaps give the exact
Zhan cross-ratio. -/
theorem intermediate_retarget_gap {A B C O : ℝ} (hAB : A<B) (hBC : B<C) (hCO : C<O) :
    let X := 1/(O-B)-1/(O-A)
    let Y := 1/(O-C)-1/(O-A)
    0<X ∧ X<Y ∧ X/Y=intermediateCross A B C O := by
  intro X Y
  have hOA : 0<O-A := sub_pos.2 (hAB.trans (hBC.trans hCO))
  have hOB : 0<O-B := sub_pos.2 (hBC.trans hCO)
  have hOC : 0<O-C := sub_pos.2 hCO
  have hX : X=(B-A)/((O-B)*(O-A)) := by dsimp [X];field_simp [hOB.ne',hOA.ne'];ring
  have hY : Y=(C-A)/((O-C)*(O-A)) := by dsimp [Y];field_simp [hOC.ne',hOA.ne'];ring
  have hXp : 0<X := by rw [hX];exact div_pos (sub_pos.2 hAB) (mul_pos hOB hOA)
  have hXY : X<Y := by
    dsimp [X,Y]
    apply sub_lt_sub_right
    exact one_div_lt_one_div_of_lt hOC (by linarith)
  refine ⟨hXp,hXY,?_⟩
  rw [hX,hY]
  unfold intermediateCross
  field_simp [hOA.ne',hOB.ne',hOC.ne',sub_ne_zero.2 (hAB.trans hBC).ne]
  ring

/-- The finite-target image drift has exactly the transformed
intermediate drift. The target charge κ−6 cancels the pre-Schwarzian
from the Möbius retargeting. -/
theorem intermediate_image_retarget_drift {k ρ A B C O : ℝ}
    (hAB : A<B) (hBC : B<C) (hCO : C<O) :
    let R := intermediateCross A B C O
    let A₁ := 1/(O-A)^2
    let A₂ := 2/(O-A)^3
    let l := (k-6)/(A-O)+intermediateG k ρ R*(1/(A-B)-1/(A-C))
    let X := 1/(O-B)-1/(O-A)
    let Y := 1/(O-C)-1/(O-A)
    (A₁*l+(k/2-3)*A₂)/A₁^2=intermediateJ k ρ X Y := by
  intro R A₁ A₂ l X Y
  have hOA : 0<O-A := sub_pos.2 (hAB.trans (hBC.trans hCO))
  have hOB : 0<O-B := sub_pos.2 (hBC.trans hCO)
  have hOC : 0<O-C := sub_pos.2 hCO
  have hAB' := sub_ne_zero.2 hAB.ne
  have hAC' := sub_ne_zero.2 (hAB.trans hBC).ne
  obtain ⟨hX,hXY,hRatio⟩ := intermediate_retarget_gap hAB hBC hCO
  have hX' : X=(B-A)/((O-B)*(O-A)) := by dsimp [X];field_simp [hOA.ne',hOB.ne'];ring
  have hY' : Y=(C-A)/((O-C)*(O-A)) := by dsimp [Y];field_simp [hOA.ne',hOC.ne'];ring
  unfold intermediateJ
  rw [show X/Y=R from hRatio]
  dsimp [A₁,A₂,l]
  rw [hX',hY']
  field_simp [hOA.ne',hOB.ne',hOC.ne',hAB',hAC',sub_ne_zero.2 hAB.ne',sub_ne_zero.2 (hAB.trans hBC).ne']
  ring

end IGBlueprint.Lib.N3_2
