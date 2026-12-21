import IGBlueprint.Lib.N3_2ZhanVDeriv
import IGBlueprint.Lib.N3_2ZhanSmooth
import Mathlib.Analysis.Calculus.DSlope

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace IGBlueprint.Lib.N3_2

/-- Zhan (4.39) in its original positive-time form. -/
def intermediateCorrection (k ρ R A1 A2 E0 Ejj Ejk X Y : ℝ) : ℝ :=
  (3-k/2)*(A2/A1-2*A1/E0)+intermediateG k ρ R*(A1/Ejj-A1/Ejk)-
    ρ/X-(k-6-ρ)/Y

/-- Its continuous extension, obtained by cancelling the actual
own seed gap with the second divided difference of the chart.
The remaining Euler derivative has no singular axis factor. -/
def intermediateCorrectionExt
    (k ρ R A1 A2 E0 Ejk Ekj Ekk Y D1 D2 : ℝ) : ℝ :=
  (3-k/2)*(A2/A1-2*A1/E0)+ρ*D2/D1+
    k*(deriv (intermediateU k ρ) R/intermediateU k ρ R)*Ekk*A1/(Ejk*Ekj)-
    intermediateG k ρ R*A1/Ejk-(k-6-ρ)/Y

theorem intermediateCorrection_eq_ext {k ρ R A1 A2 E0 Ejj Ejk Ekj Ekk X Y D1 D2 : ℝ}
    (hX : X≠0) (hD1 : D1≠0) (hEjk : Ejk≠0) (hEkj : Ekj≠0)
    (hU : intermediateU k ρ R≠0)
    (hEjj : Ejj=X*D1) (hD2 : A1-D1=X*D2)
    (hR : R=Ejj*Ekk/(Ejk*Ekj)) :
    intermediateCorrection k ρ R A1 A2 E0 Ejj Ejk X Y=
      intermediateCorrectionExt k ρ R A1 A2 E0 Ejk Ekj Ekk Y D1 D2 := by
  have he : Ejj≠0 := hEjj.symm ▸ mul_ne_zero hX hD1
  unfold intermediateCorrection intermediateCorrectionExt
  have hG := intermediateG_eq_U (k:=k) (ρ:=ρ) (x:=R)
  have h₁ : ρ*(A1/Ejj-1/X)=ρ*D2/D1 := by
    rw [hEjj]
    field_simp [hX,hD1]
    linear_combination ρ*hD2
  have h₂ : (intermediateG k ρ R-ρ)*A1/Ejj=
      k*(deriv (intermediateU k ρ) R/intermediateU k ρ R)*Ekk*A1/(Ejk*Ekj) := by
    rw [hG]
    rw [show ρ+k*R*deriv (intermediateU k ρ) R/intermediateU k ρ R-ρ=
      k*R*deriv (intermediateU k ρ) R/intermediateU k ρ R by ring,hR]
    field_simp [he,hEjk,hEkj,hU] <;> ring
  linear_combination h₁+h₂

/-- The second divided difference supplies exactly the numerator
that cancels the own positive-time seed gap. -/
theorem second_dslope_seed_gap {F : ℝ→ℝ} {x y : ℝ} (hxy : x≠y) :
    deriv F x-dslope F x y=(x-y)*dslope (dslope F x) x y := by
  have he : dslope (dslope F x) x y=(dslope F x y-deriv F x)/(y-x) := by
    rw [dslope_of_ne _ hxy.symm,slope_def_field,dslope_same]
  rw [he]
  field_simp [sub_ne_zero.mpr hxy.symm]
  ring

/-- Continuity of the actual corrected drift on a protected
parameter record, including both collapsed force gaps. -/
theorem intermediateCorrectionExt_continuousOn {S : Type} [TopologicalSpace S]
    {K : Set S} {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {R A1 A2 E0 Ejk Ekj Ekk Y D1 D2 : S→ℝ}
    (hR : ContinuousOn R K) (hA1 : ContinuousOn A1 K) (hA2 : ContinuousOn A2 K)
    (hE0 : ContinuousOn E0 K) (hEjk : ContinuousOn Ejk K) (hEkj : ContinuousOn Ekj K)
    (hEkk : ContinuousOn Ekk K) (hY : ContinuousOn Y K)
    (hD1 : ContinuousOn D1 K) (hD2 : ContinuousOn D2 K)
    (hRp : MapsTo R K (Ico 0 1))
    (hA1n : ∀ x∈K,A1 x≠0) (hE0n : ∀ x∈K,E0 x≠0)
    (hEjkn : ∀ x∈K,Ejk x≠0) (hEkjn : ∀ x∈K,Ekj x≠0)
    (hYn : ∀ x∈K,Y x≠0) (hD1n : ∀ x∈K,D1 x≠0) :
    ContinuousOn (fun x=>intermediateCorrectionExt k ρ (R x) (A1 x) (A2 x)
      (E0 x) (Ejk x) (Ekj x) (Ekk x) (Y x) (D1 x) (D2 x)) K := by
  obtain ⟨hUs,hUp⟩ := intermediateU_smooth_positive hk hk4 hρ
  have hUd : ContinuousOn (deriv (intermediateU k ρ)) (Ioo (-1:ℝ) 1) :=
    hUs.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hm : MapsTo R K (Ioo (-1:ℝ) 1) := fun x hx=>⟨by linarith [(hRp hx).1],(hRp hx).2⟩
  have hU := hUs.continuousOn.comp hR hm
  have hU' := hUd.comp hR hm
  have hUn (x : S) (hx : x∈K) : intermediateU k ρ (R x)≠0 := (hUp _ (hm hx)).ne'
  have hG : ContinuousOn (fun x=>intermediateG k ρ (R x)) K := by
    simp_rw [intermediateG_eq_U]
    exact continuousOn_const.add (((continuousOn_const.mul hR).mul hU').div hU hUn)
  unfold intermediateCorrectionExt
  exact (((continuousOn_const.mul ((hA2.div hA1 hA1n).sub
    ((continuousOn_const.mul hA1).div hE0 hE0n))).add
      ((continuousOn_const.mul hD2).div hD1 hD1n)).add
      ((((continuousOn_const.mul (hU'.div hU hUn)).mul hEkk).mul hA1).div
        (hEjk.mul hEkj) (fun x hx=>mul_ne_zero (hEjkn x hx) (hEkjn x hx)))).sub
      ((hG.mul hA1).div hEjk hEjkn) |>.sub (continuousOn_const.div hY hYn)

/-- On the axis with the other hull empty, the extended correction
is zero, as required by the unit marginal-density identity. -/
theorem intermediateCorrectionExt_other_zero {k ρ Y : ℝ} (hY : Y≠0) :
    intermediateCorrectionExt k ρ 0 1 0 Y Y Y 0 Y 1 0=0 := by
  unfold intermediateCorrectionExt
  rw [intermediateG_eq_U]
  simp only [zero_div,mul_zero,zero_mul,div_one,add_zero,zero_sub,one_mul]
  field_simp [hY]
  ring

end IGBlueprint.Lib.N3_2
