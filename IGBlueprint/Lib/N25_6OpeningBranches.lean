import IGBlueprint.Lib.N25_6BranchAgreement
import IGBlueprint.Lib.N25_6OpeningTube
import IGBlueprint.Lib.PlaneAlignment

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- Both frozen argument branches are genuine continuous branches on
the whole closed outer cap in a usable opening. The derivative lift
has its exact prescribed absolute normalization at the tip. -/
theorem opening_sameBranch_specs (o : Opening) (N : Nest) (hu : o.usable N) :
    let K := closure (points N.outer.inside)
    (ContinuousOn (Opening.sameBranch N o.f o.a.w) K ∧
      Opening.sameBranch N o.f o.a.w 0=o.a.w ∧
      ∀ z∈K,ArgOf (Opening.sameBranch N o.f o.a.w z) (o.f z)) ∧
    (ContinuousOn (Opening.sameBranch N (deriv o.f) (o.a.w+π/2)) K ∧
      Opening.sameBranch N (deriv o.f) (o.a.w+π/2) 0=o.a.w+π/2 ∧
      ∀ z∈K,ArgOf (Opening.sameBranch N (deriv o.f) (o.a.w+π/2) z) (deriv o.f z)) := by
  intro K
  obtain ⟨ho,hN,hTarget⟩ := hu
  have hz : 0<o.z.im := by linarith [ho.2.1,ho.2.2.1]
  have hK : K⊆Hbar := cap_closure_Hbar hN.2.2.1
  have hz0 : o.z≠0 := fun he=>by simpa [he] using hz
  have hP : o.poleImage≠0 := div_ne_zero
    (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0
  have hzz : o.z-star o.z≠0 := by
    intro h
    have he := congrArg Complex.im h
    simp at he
    linarith
  have hden (u : ℂ) (hu : u∈K) : u-star o.z≠0 := by
    intro h
    have he := congrArg Complex.im h
    simp at he
    have hIm : 0≤u.im := hK hu
    linarith
  have hf : ContinuousOn o.f K := (opening_closed_specs o hz).1.mono hK
  have hfn (u : ℂ) (hu : u∈K) : o.f u≠0 := by
    unfold Opening.f
    exact div_ne_zero (mul_ne_zero hP (sub_ne_zero.2 fun he=>hTarget (he ▸ hu))) (hden u hu)
  have hd (u : ℂ) (hu : u∈K) :
      deriv o.f u=o.poleImage*(o.z-star o.z)/(u-star o.z)^2 :=
    (PlaneTurn.hasDerivAt_f o.a.w 0 0 o.z o.R o.x (hden u hu)).deriv
  have hdc : ContinuousOn (deriv o.f) K := by
    apply ContinuousOn.congr ?_ hd
    intro u hu
    exact (continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow 2)
      (pow_ne_zero 2 (hden u hu))).continuousWithinAt
  have hdn (u : ℂ) (hu : u∈K) : deriv o.f u≠0 := by
    rw [hd u hu]
    exact div_ne_zero (mul_ne_zero hP hzz) (pow_ne_zero 2 (hden u hu))
  obtain ⟨⟨L,hLd,hL0,hLe⟩,⟨M,hMd,hM0,hMe⟩⟩ :=
    PlaneTurn.logsExist o.a.w 0 0 o.z o.R o.x ho.2.1 ho.2.2.1
  have h0 : (0:ℂ)∈ball 0 (3*o.R) := mem_ball_self (by linarith [ho.2.1])
  have harg : ArgOf o.a.w (o.f 0) := by
    have h := N29_1.argOf_exp_im (L 0)
    rw [hLe 0 h0,hL0] at h
    simp [Complex.mul_im] at h
    exact h
  have hdarg : ArgOf (o.a.w+π/2) (deriv o.f 0) := by
    have h := N29_1.argOf_exp_im (M 0)
    rw [hMe 0 h0,hM0] at h
    simp [Complex.mul_im,Complex.add_re,Complex.add_im,Complex.div_re] at h
    exact h
  exact ⟨sameBranch_spec_of_jordan hN (cap_frontier_jordan hN.2.2.1) hf hfn harg,
    sameBranch_spec_of_jordan hN (cap_frontier_jordan hN.2.2.1) hdc hdn hdarg⟩

end IGBlueprint.Lib.N25_6
