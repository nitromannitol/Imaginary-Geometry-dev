import InteractingSLE.Spec.Supplement.SBLwPath
import InteractingSLE.Foundations.Loewner.CapacityEstimates

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N15_4
open InteractingSLE.Theorem14.SB.Lw
open QuantumZipper (H)

/-- From a real opening outside the test disk a simple access rises to the
specified height before moving horizontally to any point at that height.
All proper times stay outside the test disk and below the height bound. -/
theorem access_above_cap {x r h : ℝ} (hx : r<x) (hr : 0<r) (hh : r<h)
    {z : ℂ} (hz : z.im=h) :
    ∃ P : ℝ→ℂ,ContinuousOn P unitInterval ∧ InjOn P unitInterval ∧ P 0=(-x:ℝ) ∧ P 1=z ∧
      ∀ t∈Ioc (0:ℝ) 1,P t∈H \ closedBall 0 r ∧ (P t).im ≤ h := by
  have hh0 : 0<h := hr.trans hh
  have hx0 : 0<x := hr.trans hx
  let V : ℝ→ℂ := fun t=>((-x:ℝ):ℂ)+(t*h:ℝ)*I
  let R : ℝ→ℂ := fun t=>((-x+t*(z.re+x):ℝ):ℂ)+(h:ℝ)*I
  have hVI (t : ℝ) : (V t).im=t*h := by simp [V]
  have hVR (t : ℝ) : (V t).re= -x := by simp [V]
  have hRI (t : ℝ) : (R t).im=h := by simp [R]
  have hRR (t : ℝ) : (R t).re= -x+t*(z.re+x) := by simp [R]
  have hV : Continuous V := by unfold V; fun_prop
  have hR : Continuous R := by unfold R; fun_prop
  have hVi : InjOn V unitInterval := by
    intro s hs t ht he
    have h := congrArg Complex.im he
    rw [hVI,hVI] at h
    exact mul_right_cancel₀ hh0.ne' h
  have hV0 : V 0=((-x:ℝ):ℂ) := by simp [V]
  have hV1 : V 1=R 0 := by simp [V,R]
  have hR1 : R 1=z := Complex.ext (by rw [hRR]; ring) (by rw [hRI,hz])
  have hVmem (s : ℝ) (hs : s∈Ioc 0 1) : V s∈H \ closedBall 0 r ∧ (V s).im ≤ h := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · change 0<(V s).im
      rw [hVI]; exact mul_pos hs.1 hh0
    · intro hm
      rw [mem_closedBall,dist_zero_right] at hm
      have h := Complex.abs_re_le_norm (V s)
      rw [hVR,abs_neg,abs_of_pos hx0] at h
      exact hx.not_ge (h.trans hm)
    · rw [hVI]; nlinarith [hs.2]
  have hRmem (s : ℝ) : R s∈H \ closedBall 0 r ∧ (R s).im ≤ h := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · change 0<(R s).im
      rwa [hRI]
    · intro hm
      rw [mem_closedBall,dist_zero_right] at hm
      have h := Complex.abs_im_le_norm (R s)
      rw [hRI,abs_of_pos hh0] at h
      exact hh.not_ge (h.trans hm)
    · rw [hRI]
  by_cases he : z.re+x=0
  · refine ⟨V,hV.continuousOn,hVi,hV0,?_,hVmem⟩
    apply Complex.ext
    · rw [hVR]; linarith
    · rw [hVI,hz,one_mul]
  · have hRi : InjOn R unitInterval := by
      intro s hs t ht hh
      have he' := congrArg Complex.re hh
      rw [hRR,hRR] at he'
      exact mul_right_cancel₀ he (show s*(z.re+x)=t*(z.re+x) by linarith)
    have hmeet : ∀ s∈unitInterval,R s∈V '' unitInterval → s=0 := by
      rintro s hs ⟨t,ht,h⟩
      have he' := congrArg Complex.re h
      rw [hVR,hRR] at he'
      apply (mul_eq_zero.mp (show s*(z.re+x)=0 by linarith)).resolve_right he
    refine ⟨concatPath V R,continuousOn_concatPath hV.continuousOn hR.continuousOn hV1,
      injOn_concatPath hV1 hVi hRi hmeet,?_,?_,?_⟩
    · simpa [concatPath] using hV0
    · rw [concatPath_eqOn_right hV1 (show (1:ℝ)∈Icc (1/2) 1 by norm_num)]
      norm_num <;> exact hR1
    · intro t ht
      by_cases ht' : t≤1/2
      · rw [concatPath_eqOn_left V R ⟨ht.1.le,ht'⟩]
        exact hVmem _ ⟨by linarith [ht.1],by linarith⟩
      · rw [concatPath_eqOn_right hV1 ⟨le_of_not_ge ht',ht.2⟩]
        exact hRmem _

end IGBlueprint.Lib.N15_4
