import IGBlueprint.Lib.N24_5ScaleCore

/-! Clean loop geometry is invariant under the positive physical
dilation and capacity translation of the stationary entrance law. -/

set_option autoImplicit false
noncomputable section
open Set
namespace IGBlueprint.Lib.N28_1ShiftClean

open IGBlueprint IGBlueprint.Lib.N24_5Scale

theorem image_viewedAt (a : PlaneRay) (d : ℝ) (J : Set ℝ) :
    (a.viewedAt d).η '' J=
      (fun z=>((Real.exp (-d):ℝ):ℂ)*z) '' (a.η '' ((fun t=>t+d) '' J)) := by
  simp only [image_image,PlaneRay.viewedAt,Function.comp_def]

theorem injOn_of_viewedAt {a : PlaneRay} {d : ℝ} {J : Set ℝ}
    (h : InjOn (a.viewedAt d).η J) : InjOn a.η ((fun t=>t+d) '' J) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
  have he' : (a.viewedAt d).η u=(a.viewedAt d).η v := by
    change ((Real.exp (-d):ℝ):ℂ)*a.η (u+d)=((Real.exp (-d):ℝ):ℂ)*a.η (v+d)
    rw [he]
  exact congrArg (fun x=>x+d) (h hu hv he')

/-- Read the original clean-loop conditions from the rescaled ones.
The statement gives the exact data in the frozen definition, using
only the earlier plane growth vocabulary. -/
theorem clean_geometry_of_viewedAt {a : PlaneRay} {d s u t : ℝ}
    (hsu : s<u) (hut : u<t)
    (he : (a.viewedAt d).η u=(a.viewedAt d).η t)
    (hI : InjOn (a.viewedAt d).η (Ico u t))
    (hzero : 0∉(a.viewedAt d).η '' Icc u t)
    (hencl : pt 0∉unboundedComp ((a.viewedAt d).η '' Icc u t))
    (hdom : (a.viewedAt d).domain t=unboundedComp ((a.viewedAt d).η '' Icc u t))
    (hD : Disjoint ((a.viewedAt d).η '' Icc u t) ((a.viewedAt d).trace s))
    (hStem : InjOn (a.viewedAt d).η (Icc s u))
    (hD' : Disjoint ((a.viewedAt d).η '' Ioo u t) ((a.viewedAt d).trace u)) :
    s+d<u+d ∧ u+d<t+d ∧ a.η (u+d)=a.η (t+d) ∧
      InjOn a.η (Ico (u+d) (t+d)) ∧ 0∉a.η '' Icc (u+d) (t+d) ∧
      pt 0∉unboundedComp (a.η '' Icc (u+d) (t+d)) ∧
      a.domain (t+d)=unboundedComp (a.η '' Icc (u+d) (t+d)) ∧
      Disjoint (a.η '' Icc (u+d) (t+d)) (a.trace (s+d)) ∧
      InjOn a.η (Icc (s+d) (u+d)) ∧ Disjoint (a.η '' Ioo (u+d) (t+d)) (a.trace (u+d)) := by
  let f (z : ℂ) := ((Real.exp (-d):ℝ):ℂ)*z
  let C := a.η '' Icc (u+d) (t+d)
  have hf : Function.Injective f := fun x y h=>mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h
  have hC : (a.viewedAt d).η '' Icc u t=f '' C := by
    rw [image_viewedAt,image_add_const_Icc]
    rfl
  have hzero' : 0∉C := fun h=>hzero (hC.symm ▸ ⟨0,h,by simp [f]⟩)
  have hD0 : dilHomeo d (pt 0)=pt 0 := by rw [coe_dilHomeo,dilation_pt,mul_zero]
  have hencl' : pt 0∉unboundedComp C := by
    intro h
    rw [hC,show f=fun z=>((Real.exp (-d):ℝ):ℂ)*z from rfl,unboundedComp_scale] at hencl
    exact hencl ⟨pt 0,h,hD0⟩
  have hdom' : a.domain (t+d)=unboundedComp C := by
    rw [PlaneRay.domain,trace_viewedAt,unboundedComp_scale,hC,
      show f=fun z=>((Real.exp (-d):ℝ):ℂ)*z from rfl,unboundedComp_scale] at hdom
    exact (dilHomeo d).injective.image_injective hdom
  have hD1 : Disjoint C (a.trace (s+d)) := by
    rw [hC,trace_viewedAt] at hD
    exact hD.of_image
  have hD2 : Disjoint (a.η '' Ioo (u+d) (t+d)) (a.trace (u+d)) := by
    rw [image_viewedAt,image_add_const_Ioo,trace_viewedAt] at hD'
    exact hD'.of_image
  have hI' := injOn_of_viewedAt hI
  rw [image_add_const_Ico] at hI'
  have hStem' := injOn_of_viewedAt hStem
  rw [image_add_const_Icc] at hStem'
  exact ⟨add_lt_add_right hsu _,add_lt_add_right hut _,hf he,hI',hzero',hencl',hdom',hD1,hStem',hD2⟩

end IGBlueprint.Lib.N28_1ShiftClean

#print axioms IGBlueprint.Lib.N28_1ShiftClean.image_viewedAt
#print axioms IGBlueprint.Lib.N28_1ShiftClean.injOn_of_viewedAt
#print axioms IGBlueprint.Lib.N28_1ShiftClean.clean_geometry_of_viewedAt
