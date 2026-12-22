import IGBlueprint.Lib.N24_3JointAbsoluteArgument
import IGBlueprint.Lib.N24_3ActualMarkedRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- Joint continuity of the real argument at the actual circle
marks gives continuous absolute driver and separator data,
including all visits to either endpoint of the cut interval. -/
theorem jointly_continuous_image_marks {T : ℝ} {e : PlaneRay}
    {b : ℝ× ℂ→ℝ} (hb : ContinuousOn b (Iic T×ˢsphere (0:ℂ) 1))
    (hU : ContinuousOn e.U (Iic T)) (hX : ContinuousOn e.X (Iic T)) :
    ContinuousOn (fun s=>imageMark (fun u=>u+b (s,cis u)) (e.U s) (e.X s)) (Iic T) := by
  have hcis : Continuous cis := Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hL {v : ℝ→ℝ} (hv : ContinuousOn v (Iic T)) :
      ContinuousOn (fun s=>v s+b (s,cis (v s))) (Iic T) := by
    apply hv.add
    exact hb.comp (continuousOn_id.prodMk (hcis.comp_continuousOn hv))
      (fun s hs=>⟨hs,mem_sphere_zero_iff_norm.2 (norm_cis _)⟩)
  exact (hL hU.neg).neg.prodMk ((hL hU.neg).sub (hL (hU.neg.sub hX)))

/-- The two real marks give the actual transformed driving access,
and the exact gap stays in the closed allowed angular interval. -/
theorem actual_image_mark_spec {ell : ℝ→ℝ} {A : ℂ→ℂ}
    (hphase : ∀ x,cis (ell x)=A (cis x))
    (hm : StrictMono ell) (hturn : ∀ x,ell (x+fullTurn)=ell x+fullTurn)
    {U X : ℝ} (hX : X∈Icc 0 fullTurn) :
    A (cis (-U))=cis (-(imageMark ell U X).1) ∧
      (imageMark ell U X).2∈Icc 0 fullTurn := by
  refine ⟨?_,(imageMark_order hm hturn hX).1⟩
  rw [←hphase (-U)]
  simp only [imageMark,neg_neg]

end IGBlueprint.Lib.N24_3
