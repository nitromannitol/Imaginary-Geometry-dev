import InteractingSLE.Foundations.Loewner.ConformalImage
import InteractingSLE.Foundations.Loewner.RealPoints
import InteractingSLE.Spec.ZhanGT4.D9Clear

/-! A surviving real endpoint is an ordinary integrated force path
through the full closed time interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem real_endpoint_flow {W : ℝ → ℝ} (hW : Continuous W) {T p : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℂ} (hu : IsForwardSol W (p : ℂ) T u) :
    let v := fun t => (gmap W t p).re
    ContinuousOn v (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, v t ≠ W t) ∧
      IntervalIntegrable (fun s => 2/(v s-W s)) volume 0 T ∧
      ∀ t ∈ Icc 0 T, v t = p + ∫ s in (0 : ℝ)..t, 2/(v s-W s) := by
  intro v
  have he : ∀ t ∈ Icc 0 T, v t = (u t).re + W t := by
    intro t ht
    simp [v,gmap,fwdMap_eq_of_isForwardSol hW hu ht]
  have hvc : ContinuousOn v (Icc 0 T) := ((continuous_re.comp_continuousOn hu.1).add hW.continuousOn).congr he
  have hg : ∀ t ∈ Icc 0 T, v t ≠ W t := by
    intro t ht h
    have him := im_eq_zero_of_isForwardSol_real hW hu ht
    have hzero : (u t).re = 0 := by linarith [he t ht]
    exact (hu.2 t ht).1 (Complex.ext (by simpa using hzero) (by simpa using him))
  have hi : IntervalIntegrable (fun s => 2/(v s-W s)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact continuousOn_const.div (hvc.sub hW.continuousOn) fun t ht => sub_ne_zero.2 (hg t ht)
  refine ⟨hvc,hg,hi,?_⟩
  intro t ht
  have h := congrArg Complex.re (hu.2 t ht).2
  have hint : (∫ r in (0 : ℝ)..t, 2 / u r) = ((∫ r in (0 : ℝ)..t, 2/(v r-W r) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht.1] at hr
    have hr' : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans ht.2⟩
    have him := im_eq_zero_of_isForwardSol_real hW hu hr'
    have hvr : u r = ((v r-W r : ℝ) : ℂ) := Complex.ext (by rw [ofReal_re,he r hr']; ring) (by simpa using him)
    rw [hvr,ofReal_div,ofReal_ofNat]
  rw [hint] at h
  simp only [add_re,sub_re,ofReal_re] at h
  rw [he t ht]
  linarith

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.real_endpoint_flow
