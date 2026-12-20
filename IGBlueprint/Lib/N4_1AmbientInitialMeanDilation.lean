import IGBlueprint.Lib.N4_1AmbientReferenceActiveDilation
import IGBlueprint.Lib.N2_2Ref

/-! The deterministic reference initial word mean has the same
positive-dilation invariance as its restarted mean. -/
set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE
open scoped Real
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand N61_1

theorem ambient_word_mean_dilation {a : ℝ} (ha : 0<a) (q : ℝ) (w : Word)
    {z : ℂ} (hz : z∈H) :
    (wdil a⁻¹ w).mean q (z/(a:ℂ))=w.mean q z := by
  let v := wdil a⁻¹ w
  have hz' : z/(a:ℂ)∈H := by
    change 0<(z/(a:ℂ)).im
    rw [div_eq_mul_inv,←ofReal_inv,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add]
    exact mul_pos (show 0<z.im from hz) (inv_pos.2 ha)
  have hmean (w : Word) (x : ℂ) (hx : x∈H) :
      w.mean q x=Impl.forceExt q (Ito.weightWord w.ρL w.ρR) w.xL w.xR x := by
    obtain ⟨u,_,hu⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData q w.ρL w.ρR w.xL w.xR
    exact (hu _ (mean_ext w q) hx).trans
      (hu _ (Impl.isBoundedHarmonicExtension_forceExt q (Ito.weightWord w.ρL w.ρR) w.xL w.xR) hx).symm
  change v.mean q (z/(a:ℂ))=w.mean q z
  rw [hmean v _ hz',hmean w _ hz]
  have hmin (x : ℝ) : min 0 (a⁻¹*x)=a⁻¹*min 0 x := by
    simpa only [mul_zero] using (mul_min_of_nonneg (a:=a⁻¹) 0 x (inv_nonneg.2 ha.le)).symm
  have hmax (x : ℝ) : max 0 (a⁻¹*x)=a⁻¹*max 0 x := by
    simpa only [mul_zero] using (mul_max_of_nonneg (a:=a⁻¹) 0 x (inv_nonneg.2 ha.le)).symm
  unfold Impl.forceExt
  simp only [Ito.weightWord,Impl.jumpExt_eq]
  change Real.pi/Real.sqrt q*(-1+2*(1-arg (z/(a:ℂ)-((0:ℝ):ℂ))/π)-
      (∑ i : Fin v.left.length,v.ρL i*(1-(1-arg (z/(a:ℂ)-(min 0 (v.xL i):ℝ))/π)))+
      (∑ i : Fin v.right.length,v.ρR i*(1-arg (z/(a:ℂ)-(max 0 (v.xR i):ℝ))/π)))=_
  rw [show arg (z/(a:ℂ)-((0:ℝ):ℂ))=arg (z-((0:ℝ):ℂ)) by simpa only [mul_zero] using ambient_arg_scaled_sub ha z 0]
  have hsumL : (∑ i : Fin v.left.length,v.ρL i*(1-(1-arg (z/(a:ℂ)-(min 0 (v.xL i):ℝ))/π)))=
      ∑ i : Fin w.left.length,w.ρL i*(1-(1-arg (z-(min 0 (w.xL i):ℝ))/π)) := by
    refine Fintype.sum_equiv (finCongr (length_left a⁻¹ w).symm) _ _ fun i => ?_
    rw [show v.xL i=a⁻¹*w.xL (Fin.cast (length_left a⁻¹ w).symm i) from congrFun (xL_wdil a⁻¹ w) i,
      hmin,ambient_arg_scaled_sub ha]
    exact congrArg (fun r => r*_) (congrFun (ρL_wdil a⁻¹ w) i)
  have hsumR : (∑ i : Fin v.right.length,v.ρR i*(1-arg (z/(a:ℂ)-(max 0 (v.xR i):ℝ))/π))=
      ∑ i : Fin w.right.length,w.ρR i*(1-arg (z-(max 0 (w.xR i):ℝ))/π) := by
    refine Fintype.sum_equiv (finCongr (length_right a⁻¹ w).symm) _ _ fun i => ?_
    rw [show v.xR i=a⁻¹*w.xR (Fin.cast (length_right a⁻¹ w).symm i) from congrFun (xR_wdil a⁻¹ w) i,
      hmax,ambient_arg_scaled_sub ha]
    exact congrArg (fun r => r*_) (congrFun (ρR_wdil a⁻¹ w) i)
  rw [hsumL,hsumR]
  rfl

end IGBlueprint.Lib.N4_1
