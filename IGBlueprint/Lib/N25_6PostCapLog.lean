import IGBlueprint.Lib.N25_6PostCapArc
import IGBlueprint.Lib.N25_6DiffBranch

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric Bornology
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper

/-- A continuous logarithm normalized at a boundary point agrees with
the principal branch throughout a sufficiently small relative collar. -/
theorem log_eq_near_anchor {K : Set ℂ} {L f : ℂ→ℂ}
    (hL : ContinuousOn L K) (hf : ContinuousOn f K)
    (hExp : ∀ z∈K,Complex.exp (L z)=f z)
    {x : ℂ} (hx : x∈K) (hpos : 0<(f x).re)
    (hAnchor : L x=Complex.log (f x)) :
    ∀ᶠ z in 𝓝[K] x,L z=Complex.log (f z) := by
  have hFc : ContinuousWithinAt (fun z=>Complex.log (f z)) K x :=
    (continuousAt_clog (Or.inl hpos)).comp_continuousWithinAt (hf x hx)
  have hc := (hL x hx).sub hFc
  have h0 : L x-Complex.log (f x)=0 := sub_eq_zero.2 hAnchor
  have ht : ∀ᶠ z in 𝓝[K] x,‖L z-Complex.log (f z)‖<π := by
    have he : (fun z=>L z-Complex.log (f z)) x∈ball (0:ℂ) π := by
      change L x-Complex.log (f x)∈ball (0:ℂ) π
      rw [h0];exact mem_ball_self Real.pi_pos
    exact Filter.mem_of_superset (hc (isOpen_ball.mem_nhds he)) fun z hz=>by
      simpa [Metric.mem_ball,dist_zero_right] using hz
  have hRe : ∀ᶠ z in 𝓝[K] x,0<(f z).re :=
    (Complex.continuous_re.continuousAt.comp_continuousWithinAt (hf x hx)) (Ioi_mem_nhds hpos)
  filter_upwards [ht,hRe,self_mem_nhdsWithin] with z hz hzr hzK
  have hfn : f z≠0 := fun h=>by rw [h] at hzr;simp at hzr
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    ((hExp z hzK).trans (Complex.exp_log hfn).symm)
  have hi := congrArg Complex.im hn
  simp [Complex.mul_im] at hi
  have hnreal : |(n:ℝ)|<1 := by
    have hb := (Complex.abs_im_le_norm (L z-Complex.log (f z))).trans_lt hz
    rw [Complex.sub_im,hi,add_sub_cancel_left,abs_mul,abs_of_pos (show 0<2*π by positivity)] at hb
    nlinarith [Real.pi_pos]
  have hn0 : n=0 := by
    have h₁ : (-1:ℤ)<n := by exact_mod_cast (abs_lt.1 hnreal).1
    have h₂ : n<1 := by exact_mod_cast (abs_lt.1 hnreal).2
    omega
  simpa [hn0] using hn

/-- The normalized numerator logarithm exists on every bounded Jordan
face whose real boundary is one interval, and is principal all along
that interval. No round cap or origin normalization is required. -/
theorem jordan_face_target_log {U : Set ℂ} (ho : IsOpen U) (hc : IsConnected U)
    (hb : IsBounded U) (hJ : LQGMetric.JordanMap.IsJordanCurve (frontier U))
    {l r : ℝ} (hlr : l<r)
    (hflat : ∀ x∈Icc l r,(x:ℂ)∈frontier U)
    {a : ℂ} (ha : 0<a.im) (haU : a∉closure U) :
    ∃ L : ℂ→ℂ,ContinuousOn L (closure U) ∧ DifferentiableOn ℂ L U ∧
      (∀ z∈closure U,Complex.exp (L z)=I*(z-a)) ∧
      (∀ x∈Icc l r,L x=Complex.log (I*((x:ℂ)-a))) := by
  let f (z : ℂ) := I*(z-a)
  have hf : Continuous f := continuous_const.mul (continuous_id.sub continuous_const)
  have hn (z : ℂ) (hz : z∈closure U) : f z≠0 :=
    mul_ne_zero Complex.I_ne_zero (sub_ne_zero.2 fun he=>haU (he ▸ hz))
  have hrU : (r:ℂ)∈closure U := frontier_subset_closure (hflat r (right_mem_Icc.2 hlr.le))
  obtain ⟨L,hLc,hLr,hLe⟩ := exists_log_jordan_closure ho hc hb hJ hf.continuousOn hn hrU
    (Complex.exp_log (hn r hrU))
  have hLd : DifferentiableOn ℂ L U := by
    intro z hz
    exact (differentiableAt_of_exp_eq ho
      ((differentiable_const _).mul (differentiable_id.sub_const _)).differentiableOn
      (hLc.mono subset_closure) (fun z hz=>hLe z (subset_closure hz)) hz).differentiableWithinAt
  let K : Set ℂ := ofReal '' Icc l r
  have hKU : K⊆closure U := by
    rintro _ ⟨x,hx,rfl⟩
    exact frontier_subset_closure (hflat x hx)
  have hKc : IsPreconnected K :=
    (isPreconnected_Icc (a := l) (b := r)).image Complex.ofReal continuous_ofReal.continuousOn
  have hpos (z : ℂ) (hz : z∈K) : 0<(f z).re := by
    obtain ⟨x,hx,rfl⟩ := hz
    simpa [f,Complex.mul_re] using ha
  have hlog : ContinuousOn (fun z=>Complex.log (f z)) K := fun z hz=>
    (continuousAt_clog (Or.inl (hpos z hz))).comp_continuousWithinAt (hf.continuousWithinAt)
  refine ⟨L,hLc,hLd,hLe,fun x hx=>?_⟩
  have he := log_sub_constant hKc (hLc.mono hKU) hlog
    (fun z hz=>(hLe z (hKU hz)).trans (Complex.exp_log (hn z (hKU hz))).symm)
    (show (x:ℂ)∈K from ⟨x,hx,rfl⟩)
    (show (r:ℂ)∈K from ⟨r,right_mem_Icc.2 hlr.le,rfl⟩)
  exact sub_eq_zero.1 (he.trans (sub_eq_zero.2 hLr))

end IGBlueprint.Lib.N25_6
