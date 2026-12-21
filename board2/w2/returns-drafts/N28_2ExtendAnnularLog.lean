import IGBlueprint.Lib.N28_2AnnularDeckCalibration
import IGBlueprint.Lib.N24_3ClosedArgument

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N24_3

/-- Extend the one actual holomorphic relative logarithm through
the reflected outer collar. Its real part is fixed by the norm
of the nonzero extended exponential; its imaginary part is the
canonical closed argument from the marked chart construction. -/
theorem extend_annular_log {r : ℝ} (hr : 0<r) (hr1 : r<1)
    {V : Set ℂ} (hV : IsOpen V) (hOuter : sphere (0:ℂ) 1⊆V)
    {G E : ℂ→ℂ} (hG : ContinuousOn G (D \ ball 0 r))
    (hE : DifferentiableOn ℂ E V) (hEn : ∀ z∈V,E z≠0)
    (hGV : ContinuousOn G (D∩V)) (hExp : ∀ z∈D∩V,Complex.exp (G z)=E z) :
    ∃ G' : ℂ→ℂ,ContinuousOn G' (closedBall 0 1 \ ball 0 r) ∧
      EqOn G' G D ∧ ∀ z∈sphere 0 1,Complex.exp (G' z)=E z := by
  let b := fun z=>(G z).im
  have hArg (z : ℂ) (hz : z∈D∩V) : ArgOf (b z) (E z) := by
    rw [←hExp z hz];exact N29_1.argOf_exp_im _
  obtain ⟨hB,hBa⟩ := closedArgument_spec hV hE hEn
    (Complex.continuous_im.comp_continuousOn hGV) hArg
  let H := fun z=>(Real.log ‖E z‖:ℂ)+closedArgument b z*Complex.I
  have hH : ContinuousOn H (closure D∩V) := by
    have hNorm := (hE.continuousOn.mono inter_subset_right).norm
    have hLog := hNorm.log (fun z hz=>norm_ne_zero_iff.2 (hEn z hz.2))
    exact (Complex.continuous_ofReal.comp_continuousOn hLog).add
      ((Complex.continuous_ofReal.comp_continuousOn hB).mul continuousOn_const)
  have hEq (z : ℂ) (hz : z∈D∩V) : H z=G z := by
    have hNorm : Real.log ‖E z‖=(G z).re := by rw [←hExp z hz,Complex.norm_exp,Real.log_exp]
    rw [H,closedArgument,if_pos hz.1,hNorm]
    exact Complex.re_add_im _
  let G' := fun z=>if z∈D then G z else H z
  refine ⟨G',?_,fun z hz=>if_pos hz,?_⟩
  · intro q hq
    by_cases hqD : q∈D
    · have hS : (closedBall (0:ℂ) 1 \ ball 0 r)∩D⊆D \ ball 0 r := fun z hz=>⟨hz.2,hz.1.2⟩
      have hGc := (hG q ⟨hqD,hq.2⟩).mono hS
      have he : G'=ᶠ[𝓝[(closedBall (0:ℂ) 1 \ ball 0 r)∩D] q] G := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact if_pos hz.2
      have hh := hGc.congr_of_eventuallyEq he (if_pos hqD)
      rwa [nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hqD))] at hh
    · have hqS : q∈sphere (0:ℂ) 1 := by
        apply mem_sphere_zero_iff_norm.2
        exact le_antisymm (mem_closedBall_zero_iff.1 hq.1) (le_of_not_gt fun h=>hqD (mem_ball_zero_iff.2 h))
      have hqV := hOuter hqS
      have hqCl : q∈closure D := by rw [closure_ball 0 one_ne_zero];exact hq.1
      have hHc := (hH q ⟨hqCl,hqV⟩).mono (show (closedBall (0:ℂ) 1 \ ball 0 r)∩V⊆closure D∩V from
        fun z hz=>⟨by rw [closure_ball 0 one_ne_zero];exact hz.1.1,hz.2⟩)
      have he : G'=ᶠ[𝓝[(closedBall (0:ℂ) 1 \ ball 0 r)∩V] q] H := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        by_cases h : z∈D
        · simp [G',h,hEq z ⟨h,hz.2⟩]
        · simp [G',h]
      have hh := hHc.congr_of_eventuallyEq he (if_neg hqD)
      rwa [nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hV.mem_nhds hqV))] at hh
  · intro z hz
    have hzN := mem_sphere_zero_iff_norm.1 hz
    have hzD : z∉D := by rw [show D=ball (0:ℂ) 1 from rfl,mem_ball_zero_iff,hzN];exact lt_irrefl _
    have hzCl : z∈closure D := by rw [closure_ball 0 one_ne_zero];exact mem_closedBall_zero_iff.2 hzN.le
    have hzV := hOuter hz
    rw [G',if_neg hzD,H,Complex.exp_add,Complex.ofReal_exp,Real.exp_log (norm_pos_iff.2 (hEn z hzV))]
    exact (hBa z ⟨hzCl,hzV⟩).2.symm

end IGBlueprint.Lib.N28_2
