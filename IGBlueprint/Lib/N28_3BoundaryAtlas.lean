import IGBlueprint.Lib.N29_1OpeningDiskChart
import IGBlueprint.Lib.N29_1OpeningCalibratedMean
import SupercriticalConformalCovariance.Reversal.Inverse
import InteractingSLE.Foundations.PrimeEnd.Basic
import SupercriticalConformalCovariance.ZBConformal.GFFLaw

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal SupercriticalConformalCovariance.Reversal
open LQGMetric QuantumZipper.CA

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1

/-- Two fixed half-plane charts of the full disk, with antipodal poles. -/
def boundaryAtlas (i : Fin 2) : Opening :=
  PlaneTurn.before (if i = 0 then 0 else π) 0 0 Complex.I 1 0

theorem boundaryAtlas_conformal (i : Fin 2) : IsConformalBijection (boundaryAtlas i).f hWin dWin :=
  opening_full_disk _ _ _ _ _ _ (by simp)

theorem boundaryAtlas_pole_zero : (boundaryAtlas 0).poleImage = -1 := by
  change cis 0 * star Complex.I / Complex.I = -1
  simp [cis,div_eq_iff Complex.I_ne_zero]

theorem boundaryAtlas_pole_one : (boundaryAtlas 1).poleImage = 1 := by
  change cis π * star Complex.I / Complex.I = 1
  simp [cis,Complex.exp_mul_I,div_eq_iff Complex.I_ne_zero]

/-- The entire anchoring annulus lies in a small neighborhood of the
driver on the unit circle. Thus one of the two reference poles misses
every point of the anchoring interval of any valid opening. -/
theorem opening_bank_ne_reference_pole (w v ρ : ℝ) (z : ℂ) (R x : ℝ)
    (hv : (PlaneTurn.before w v ρ z R x).valid) :
    ∃ i : Fin 2, ∀ u ∈ (PlaneTurn.before w v ρ z R x).interval,
      (PlaneTurn.before w v ρ z R x).f (u : ℂ) ≠ (boundaryAtlas i).poleImage := by
  let o := PlaneTurn.before w v ρ z R x
  have hR : 0 < R := hv.2.1
  have hz : 8*R < z.im := hv.2.2.1
  have hzpos : 0 < z.im := by linarith
  have hdist (u : ℝ) (hu : u ∈ o.interval) : dist (o.f (u : ℂ)) (cis w) < 1 := by
    have hU := (anchor_interval_sign hv hu).1.2
    have hz0 : z ≠ 0 := by intro h; rw [h,Complex.zero_im] at hzpos; exact (lt_irrefl _ hzpos)
    have hden : (u : ℂ)-star z ≠ 0 := by
      intro h
      have hh := congrArg Complex.im h
      simp at hh
      linarith
    have hEq : o.f (u : ℂ)-cis w = cis w*(u : ℂ)*(star z-z)/(z*((u : ℂ)-star z)) := by
      change cis w*star z/z*((u : ℂ)-z)/((u : ℂ)-star z)-cis w = _
      field_simp [hz0,hden]
      ring
    have hnormZ : z.im ≤ ‖z‖ := Complex.im_le_norm _
    have hnormden : z.im ≤ ‖(u : ℂ)-star z‖ := by
      have h := Complex.im_le_norm ((u : ℂ)-star z)
      simpa using h
    have hdiff : ‖star z-z‖ ≤ 2*‖z‖ := by
      calc _ ≤ ‖star z‖+‖z‖ := norm_sub_le _ _
        _ = _ := by rw [norm_star]; ring
    simp only [dist_eq_norm,hEq,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      ArcNonconstancy.norm_cis,one_mul]
    refine lt_of_le_of_lt (b := 2*|u| / z.im) ?_ ?_
    · apply (div_le_div_iff₀ (mul_pos (norm_pos_iff.2 hz0) (norm_pos_iff.2 hden)) hzpos).2
      calc |u| *‖star z-z‖*z.im ≤ |u| *(2*‖z‖)*z.im :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)) hzpos.le
        _ = 2*|u| *‖z‖*z.im := by ring
        _ ≤ 2*|u| *(‖z‖*‖(u : ℂ)-star z‖) := by
          rw [← mul_assoc]
          gcongr
    · apply (div_lt_iff₀ hzpos).2
      linarith [hU]
  by_cases h : 1 ≤ dist (cis w) (1 : ℂ)
  · refine ⟨1,fun u hu he => ?_⟩
    have h' := hdist u hu
    change o.f (u : ℂ) = (boundaryAtlas 1).poleImage at he
    rw [he,boundaryAtlas_pole_one,dist_comm] at h'
    linarith
  · have htotal := dist_triangle (1 : ℂ) (cis w) (-1)
    rw [dist_comm (1 : ℂ) (cis w),show dist (1 : ℂ) (-1) = 2 by norm_num [dist_eq_norm]] at htotal
    have h' : 1 ≤ dist (cis w) (-1 : ℂ) := by linarith
    refine ⟨0,fun u hu he => ?_⟩
    have hh := hdist u hu
    change o.f (u : ℂ) = (boundaryAtlas 0).poleImage at he
    rw [he,boundaryAtlas_pole_zero,dist_comm] at hh
    linarith

/-- The literal inverse rational map is the inverse on the disk. -/
theorem opening_inv_f_inside (o : Opening) (hz : 0 < o.z.im) {u : ℂ} (hu : 0 < u.im) :
    o.f u ≠ o.poleImage ∧ o.inv (o.f u) = u := by
  have hz0 : o.z ≠ 0 := fun h => by rw [h,Complex.zero_im] at hz; exact (lt_irrefl _ hz)
  have hP : o.poleImage ≠ 0 := div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0
  have hden := PlaneTurn.sub_star_ne o.z hz hu
  have hzz : o.z ≠ star o.z := by
    intro h
    have hh := congrArg Complex.im h
    simp at hh
    linarith
  have himage : o.f u*(u-star o.z) = o.poleImage*(u-o.z) := by
    unfold Opening.f
    exact div_mul_cancel₀ _ hden
  have hne : o.f u ≠ o.poleImage := by
    intro h
    rw [h] at himage
    have hh := mul_left_cancel₀ hP himage
    exact hzz (by linear_combination hh)
  refine ⟨hne,(div_eq_iff (sub_ne_zero.2 hne)).2 ?_⟩
  change o.f u*star o.z-o.poleImage*o.z = u*(o.f u-o.poleImage)
  linear_combination -himage

/-- Any two opening coordinates on the disk differ by a positive
determinant real Möbius map of the half-plane. -/
theorem opening_chart_change (o₀ o : Opening) (h₀ : 0 < o₀.z.im) (hz : 0 < o.z.im)
    (hf₀ : IsConformalBijection o₀.f hWin dWin) (hf : IsConformalBijection o.f hWin dWin) :
    ∃ a b c d : ℝ, 0 < a*d-b*c ∧
      (∀ z ∈ points hWin, o.inv (o₀.f z) = realMobius a b c d z) ∧
      (∀ z ∈ points hWin, o₀.inv (o.f z) = realMobius d (-b) (-c) a z) := by
  let E := points dWin
  let H := points hWin
  have hinv (O : Opening) (hZ : 0 < O.z.im) (hF : IsConformalBijection O.f H E) :
      EqOn O.inv (Function.invFunOn O.f H) E := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := hF.2.surjOn hy
    rw [(opening_inv_f_inside O hZ hu).2,hF.2.injOn.leftInvOn_invFunOn hu]
  have hinvConformal (O : Opening) (hZ : 0 < O.z.im) (hF : IsConformalBijection O.f H E) :
      IsConformalBijection O.inv E H := by
    have hI := hinv O hZ hF
    have hi := inverse_conformal hF
    exact ⟨hi.1.congr hI,hi.2.congr hI.symm⟩
  let ψ : InteractingSLE.HChart E := ⟨o₀.inv,hinvConformal o₀ h₀ hf₀⟩
  let χ : InteractingSLE.HChart E := ⟨o.inv,hinvConformal o hz hf⟩
  obtain ⟨a,b,c,d,hdet,he⟩ := ψ.exists_realMobius dWin.isOpen χ
  have hcomp (z : ℂ) (hz' : z ∈ H) : o.inv (o₀.f z) = realMobius a b c d z := by
    have h := he (hf₀.2.mapsTo hz')
    change o.inv (o₀.f z) = realMobius a b c d (o₀.inv (o₀.f z)) at h
    rwa [(opening_inv_f_inside o₀ h₀ hz').2] at h
  refine ⟨a,b,c,d,hdet,hcomp,fun z hz' => ?_⟩
  let y := o₀.inv (o.f z)
  have hy : y ∈ H := (hinvConformal o₀ h₀ hf₀).2.mapsTo (hf.2.mapsTo hz')
  have heq : o₀.f y = o.f z := by
    dsimp [y]
    rw [hinv o₀ h₀ hf₀ (hf.2.mapsTo hz')]
    exact (Function.invFunOn_pos (hf₀.2.surjOn (hf.2.mapsTo hz'))).2
  have h := hcomp y hy
  rw [heq,(opening_inv_f_inside o hz hz').2] at h
  change y = realMobius d (-b) (-c) a z
  rw [h,realMobius_inv_apply hdet hy]

end IGBlueprint.Lib.N28_3
