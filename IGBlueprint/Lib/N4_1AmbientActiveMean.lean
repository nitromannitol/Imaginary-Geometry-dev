import IGBlueprint.Lib.N4_1AmbientEvolutionMeanRead
import IGBlueprint.Lib.N4_1AmbientWinding

/-! The genuine field-free mean is continuous all the way to a finite
closed observation time for each point still in the active domain. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE
open scoped NNReal Real
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} {q : ℝ} {w : Word} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 400000 in
theorem ambient_active_evolution_mean_continuous (ω : Ω)
    (hW : Continuous (W · ω)) (hL : ∀ i, Continuous (VL i · ω))
    (hR : ∀ i, Continuous (VR i · ω))
    {T : ℝ≥0} {z : ℂ} (hz : z∈H\fwdHull (Ito.rpath (W · ω)) T) :
    ContinuousOn (fun t : ℝ => couplingMean q (Ito.rpath (W · ω)) t
      (ambientEvolutionMean q w W VL VR ω t.toNNReal) z) (Icc 0 (T:ℝ)) := by
  let f (t : ℝ) := fwdMap (Ito.rpath (W · ω)) t z
  let l (i : Fin w.left.length) (t : ℝ) := min 0 (VL i t.toNNReal ω-W t.toNNReal ω)
  let r (i : Fin w.right.length) (t : ℝ) := max 0 (VR i t.toNNReal ω-W t.toNNReal ω)
  have hWr : Continuous (Ito.rpath (W · ω)) := hW.comp continuous_real_toNNReal
  have hf : ContinuousOn f (Icc 0 (T:ℝ)) := Ito.continuousOn_fwdMap_time' hWr T.coe_nonneg hz
  have hH (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : f t∈H :=
    Ito.im_fwdMap_pos hWr T.coe_nonneg hz ht
  have harg (v : ℝ → ℝ) (hv : Continuous v) : ContinuousOn (fun t => arg (f t-(v t:ℂ))) (Icc 0 (T:ℝ)) := by
    intro t ht
    apply (continuousAt_arg (mem_slitPlane_iff.2 (Or.inr ?_))).comp_continuousWithinAt
      ((hf t ht).sub (continuous_ofReal.comp hv).continuousWithinAt)
    change (f t-(v t:ℂ)).im≠0
    rw [sub_im,ofReal_im,sub_zero]
    exact (hH t ht).ne'
  have h0 : ContinuousOn (fun t => arg (f t)) (Icc 0 (T:ℝ)) := by
    simpa only [ofReal_zero,sub_zero] using harg (fun _ => 0) continuous_const
  have hl (i : Fin w.left.length) : Continuous (l i) :=
    continuous_const.min (((hL i).sub hW).comp continuous_real_toNNReal)
  have hr (i : Fin w.right.length) : Continuous (r i) :=
    continuous_const.max (((hR i).sub hW).comp continuous_real_toNNReal)
  have hLeft : ContinuousOn (fun t => ∑ i,w.ρL i*(arg (f t-(l i t:ℂ))/π)) (Icc 0 (T:ℝ)) :=
    continuousOn_finset_sum _ fun i _ => continuousOn_const.mul ((harg (l i) (hl i)).div_const _)
  have hRight : ContinuousOn (fun t => ∑ i,w.ρR i*(1-arg (f t-(r i t:ℂ))/π)) (Icc 0 (T:ℝ)) :=
    continuousOn_finset_sum _ fun i _ => continuousOn_const.mul (continuousOn_const.sub ((harg (r i) (hr i)).div_const _))
  have hwind := Complex.continuous_im.comp_continuousOn (Ito.continuousOn_logDerivFwd hWr T.coe_nonneg hz)
  have hU : ContinuousOn (fun t => lam q*(1-2*(arg (f t)/π)-
      (∑ i,w.ρL i*(arg (f t-(l i t:ℂ))/π))+
      (∑ i,w.ρR i*(1-arg (f t-(r i t:ℂ))/π)))) (Icc 0 (T:ℝ)) :=
    continuousOn_const.mul (((continuousOn_const.sub (continuousOn_const.mul (h0.div_const _))).sub hLeft).add hRight)
  have hwind' : ContinuousOn (fun t => chi q*(logDerivFwd (Ito.rpath (W · ω)) t z).im) (Icc 0 (T:ℝ)) :=
    continuousOn_const.mul hwind
  refine (hU.sub hwind').congr ?_
  intro t ht
  unfold couplingMean ambientEvolutionMean
  change lam q*(-1+2*Impl.jumpExt 0 (f t)-
      (∑ i,w.ρL i*(1-Impl.jumpExt (l i t) (f t)))+
      (∑ i,w.ρR i*Impl.jumpExt (r i t) (f t)))-chi q*(logDerivFwd (Ito.rpath (W · ω)) t z).im = _
  simp only [Pi.sub_apply,Impl.jumpExt_eq,ofReal_zero,sub_zero,sub_sub_cancel]
  ring

end IGBlueprint.Lib.N4_1
