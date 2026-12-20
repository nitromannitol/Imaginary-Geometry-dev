import InteractingSLE.Spec.Supplement.R6RefPhase
import IGBlueprint.Lib.N4_6PositiveReal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N15_4
open QuantumZipper (H Hbar)
open QuantumZipper.CA (schwarzReflect)
open InteractingSLE.R16

/-- A conformal chart of the half-plane that is real on a genuine open
base interval has one holomorphic reflection on an open neighborhood of
that interval, with a positive real derivative and injectivity up to the base. -/
theorem chart_reflection {F : ℂ→ℂ} (hFd : DifferentiableOn ℂ F H)
    (hFc : ContinuousOn F Hbar) (hFi : InjOn F H) (hFH : MapsTo F H H)
    {l r : ℝ} (hreal : ∀ x∈Ioo l r,(F x).im=0) :
    let g := schwarzReflect F
    ∃ U : Set ℂ,IsOpen U ∧ DifferentiableOn ℂ g U ∧
      (∀ z : ℂ,0<z.im ∨ (z.im=0 ∧ z.re∈Ioo l r) → z∈U) ∧
      InjOn g {z : ℂ | 0<z.im ∨ (z.im=0 ∧ z.re∈Ioo l r)} ∧
      StrictMonoOn (fun x : ℝ=>(g x).re) (Ioo l r) ∧
      (∀ x∈Ioo l r,∃ d : ℝ,0<d ∧ deriv g x=d) ∧ EqOn g F Hbar := by
  intro g
  let R (x : ℝ) := min (x-l) (r-x)/2
  let U := H ∪ ⋃ x : Ioo l r,ball (x.val:ℂ) (R x.val)
  have hRpos (x : ℝ) (hx : x∈Ioo l r) : 0<R x := div_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)) (by norm_num)
  have hU : IsOpen U := QuantumZipper.isOpen_H.union (isOpen_iUnion fun _=>isOpen_ball)
  have hEq : EqOn g F Hbar := fun z hz=>if_pos hz
  have hRBC (x : ℝ) (hx : x∈Ioo l r) : IsRealBoundaryConformal F x (R x) := by
    refine ⟨hFd.mono inter_subset_left,hFc.mono inter_subset_left,?_,hFH.mono_left inter_subset_left,hFi.mono inter_subset_left⟩
    intro z hz him
    have hzreal : z=(z.re:ℂ) := Complex.ext rfl (by simp [him])
    have hzr : |z.re-x|<R x := by rwa [hzreal,mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hz
    dsimp [R] at hzr
    rw [hzreal]
    exact hreal _ ⟨by linarith [hx.1,(abs_lt.mp hzr).1,min_le_left (x-l) (r-x)],by linarith [hx.2,(abs_lt.mp hzr).2,min_le_right (x-l) (r-x)]⟩
  have hgd : DifferentiableOn ℂ g U := by
    intro z hz
    rcases hz with hz|hz
    · have he : g=ᶠ[𝓝 z] F := by
        filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
        exact hEq (show 0<w.im from hw).le
      exact ((hFd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).congr_of_eventuallyEq he).differentiableWithinAt
    · obtain ⟨x,hx⟩ := mem_iUnion.1 hz
      exact ((hRBC x x.property).differentiableOn_schwarzReflect.differentiableAt (isOpen_ball.mem_nhds hx)).differentiableWithinAt
  have hsub (z : ℂ) (hz : 0<z.im ∨ (z.im=0 ∧ z.re∈Ioo l r)) : z∈U := by
    rcases hz with hz|⟨hz,hzr⟩
    · exact Or.inl hz
    · right
      have he : z=(z.re:ℂ) := Complex.ext rfl (by simp [hz])
      refine mem_iUnion.2 ⟨⟨z.re,hzr⟩,?_⟩
      change z∈ball (z.re:ℂ) (R z.re)
      rw [mem_ball,dist_eq_norm,show z-(z.re:ℂ)=0 by exact sub_eq_zero.mpr he,norm_zero]
      exact hRpos _ hzr
  have hder (x : ℝ) (hx : x∈Ioo l r) : ∃ d : ℝ,0<d ∧ deriv g x=d := by
    have h := (hRBC x hx).deriv_schwarzReflect_pos (mem_ball_self (hRpos x hx))
    exact ⟨(deriv g x).re,h.2,Complex.ext rfl (by simpa using h.1)⟩
  have hdreal (x : ℝ) (hx : x∈Ioo l r) : HasDerivAt (fun x : ℝ=>(g x).re) (deriv g x).re x :=
    ((hgd.differentiableAt (hU.mem_nhds (hsub x (Or.inr ⟨by simp,by simpa using hx⟩)))).hasDerivAt).real_of_complex
  have hmono : StrictMonoOn (fun x : ℝ=>(g x).re) (Ioo l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx=>(hdreal x hx).continuousAt.continuousWithinAt)
    intro x hx
    have hx' := interior_subset hx
    obtain ⟨d,hd,hde⟩ := hder x hx'
    rw [(hdreal x hx').deriv,hde,Complex.ofReal_re]
    exact hd
  have hgH (z : ℂ) (hz : 0<z.im) : g z∈H := by rw [hEq hz.le]; exact hFH hz
  have hgR (z : ℂ) (hz : z.im=0) (hzr : z.re∈Ioo l r) : (g z).im=0 := by
    have he : z=(z.re:ℂ) := Complex.ext rfl (by simp [hz])
    rw [hEq hz.ge,he]; exact hreal _ hzr
  refine ⟨U,hU,hgd,hsub,?_,hmono,hder,hEq⟩
  intro z hz w hw he
  rcases hz with hz|⟨hz,hzr⟩ <;> rcases hw with hw|⟨hw,hwr⟩
  · rw [hEq hz.le,hEq hw.le] at he; exact hFi hz hw he
  · have h : 0<(g z).im := hgH z hz; rw [he,hgR w hw hwr] at h; exact False.elim (lt_irrefl _ h)
  · have h : 0<(g w).im := hgH w hw; rw [←he,hgR z hz hzr] at h; exact False.elim (lt_irrefl _ h)
  · have hzr' : z=(z.re:ℂ) := Complex.ext rfl (by simp [hz])
    have hwr' : w=(w.re:ℂ) := Complex.ext rfl (by simp [hw])
    rw [hzr',hwr'] at he ⊢
    exact congrArg Complex.ofReal (hmono.injOn hzr hwr (congrArg Complex.re he))

end IGBlueprint.Lib.N15_4
