import IGBlueprint.Lib.N4_1ClosedForcePath
import InteractingSLE.Spec.Supplement.Aux10FullLocal
import InteractingSLE.Spec.Sec6.DrivingArgLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open IGBlueprint InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

/-- A surviving real forward solution supplies a closed uncentered
force coordinate, preserving its original side of the driver. -/
theorem real_forward_closed {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0=0)
    {T x : ℝ} (hT : 0<T) (hx : x≠0) {v : ℝ → ℂ} (hv : IsForwardSol W x T v) :
    let u := fun t => (v t).re+W t
    ContinuousOn u (Icc 0 T) ∧ ClosedForce W u T ∧ u 0=x ∧
      (∀ t∈Icc 0 T,u t≠W t) ∧ ∀ t∈Icc 0 T, u t-W t<0 ↔ x<0 := by
  intro u
  have hreal (t : ℝ) (ht : t∈Icc 0 T) : ((v t).re:ℂ)=v t :=
    Complex.ext (by simp) (by simpa using (im_isForwardSol_real hW hT.le hv t ht).symm)
  have hn (t : ℝ) (ht : t∈Icc 0 T) : (v t).re≠0 := fun h => (hv.2 t ht).1 (by rw [←hreal t ht,h,ofReal_zero])
  have huc : ContinuousOn u (Icc 0 T) := (continuous_re.comp_continuousOn hv.1).add hW.continuousOn
  have hsafe (t : ℝ) (ht : t∈Icc 0 T) : u t≠W t := fun h => hn t ht (by dsimp [u] at h; linarith)
  have hu0 : u 0=x := by
    change (v 0).re+W 0=x
    have h := (hv.2 0 ⟨le_rfl,hT.le⟩).2
    simp only [intervalIntegral.integral_same,add_zero] at h
    rw [h,sub_re,ofReal_re,ofReal_re]
    ring
  have hsign (t : ℝ) (ht : t∈Icc 0 T) : u t-W t<0 ↔ x<0 := by
    change (v t).re+W t-W t<0 ↔ x<0
    rw [add_sub_cancel_right]
    rcases lt_or_gt_of_ne hx with h|h
    · exact iff_of_true (re_neg_isForwardSol_real hW hT.le hv (hW0.symm ▸ h) t ht) h
    · exact iff_of_false (not_lt_of_gt (re_pos_isForwardSol_real hW hT.le hv (hW0.symm ▸ h) t ht)) (not_lt_of_gt h)
  have hi : IntervalIntegrable (fun t => 2/(u t-W t)) volume 0 T :=
    (continuousOn_const.div (huc.sub hW.continuousOn) (fun t ht => sub_ne_zero.mpr (hsafe t ht))).intervalIntegrable_of_Icc hT.le
  have hi' (t : ℝ) (ht : t∈Icc 0 T) : IntervalIntegrable (fun r => 2/(u r-W r)) volume 0 t :=
    hi.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
  have he (t : ℝ) (ht : t∈Icc 0 T) : u t=u 0+∫ r in (0:ℝ)..t,2/(u r-W r) := by
    have h := (hv.2 t ht).2
    have hcast : (∫ r in (0:ℝ)..t,(2:ℂ)/v r)=((∫ r in (0:ℝ)..t,2/(u r-W r):ℝ):ℂ) := by
      rw [←intervalIntegral.integral_ofReal]
      apply intervalIntegral.integral_congr
      intro r hr
      have hr' : r∈Icc 0 T := by rw [uIcc_of_le ht.1] at hr; exact ⟨hr.1,hr.2.trans ht.2⟩
      change (2:ℂ)/v r=((2/(u r-W r):ℝ):ℂ)
      rw [←hreal r hr']
      change (2:ℂ)/((v r).re:ℂ)=((2/((v r).re+W r-W r):ℝ):ℂ)
      rw [add_sub_cancel_right,ofReal_div,ofReal_ofNat]
    rw [hcast] at h
    have h' := congrArg Complex.re h
    simp only [add_re,sub_re,ofReal_re] at h'
    rw [hu0]
    change (v t).re+W t=x+∫ r in (0:ℝ)..t,2/(u r-W r)
    linarith
  refine ⟨huc,?_,hu0,hsafe,hsign⟩
  apply closed_force hT huc (fun t ht => hi' t ⟨ht.1,ht.2.le⟩) (fun t ht => he t ⟨ht.1,ht.2.le⟩)
  · rcases lt_or_gt_of_ne hx with h|h
    · exact Or.inl fun t ht => sub_nonpos.mp ((hsign t ⟨ht.1,ht.2.le⟩).2 h).le
    · refine Or.inr fun t ht => ?_
      have he := (hsign t ⟨ht.1,ht.2.le⟩).not.mpr (not_lt_of_gt h)
      linarith
  · exact ae_of_all _ fun t ht => (hsafe t ⟨ht.1.le,ht.2.le⟩).symm

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.real_forward_closed
