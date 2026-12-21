import IGBlueprint.Lib.N25_6BranchAgreement
import IGBlueprint.Lib.N25_6OpeningTube
import IGBlueprint.Lib.RadialLog
import IGBlueprint.Lib.N5_3LiftDivide

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- The continuous branch on the whole closed cap is holomorphic in its
interior and agrees with the principal branch along the real base,
where the rotated target difference has positive real part. -/
theorem cap_target_log {C : Cap} (hC : C.valid) {a : ℂ} (ha : 0<a.im)
    (haK : a∉closure (points C.inside)) :
    ∃ L : ℂ→ℂ,
      ContinuousOn L (closure (points C.inside)) ∧
      DifferentiableOn ℂ L (points C.inside) ∧
      (∀ z∈closure (points C.inside),Complex.exp (L z)=I*(z-a)) ∧
      ∀ x∈C.flat,L x=Complex.log (I*((x:ℂ)-a)) := by
  let U := points C.inside
  let K := closure U
  let f (z : ℂ) := I*(z-a)
  have hconn : IsConnected U := by
    letI : SimplyConnectedSpace U := N4_1.cap_simplyConnected hC
    exact isConnected_iff_connectedSpace.2 inferInstance
  have h0 : (0:ℂ)∈K := by
    simpa using N4_1.cap_real_mem_closure hC
      (show (0:ℝ)∈C.flat from ⟨hC.1.le,hC.2.1.le⟩)
  have hf : Continuous f := continuous_const.mul (continuous_id.sub continuous_const)
  have hfn (z : ℂ) (hz : z∈K) : f z≠0 :=
    mul_ne_zero Complex.I_ne_zero (sub_ne_zero.2 fun h=>haK (h ▸ hz))
  obtain ⟨L,hLc,hL0,hLe⟩ := exists_log_jordan_closure C.inside.isOpen hconn
    ((N4_1.isCompact_closure_cap hC).isBounded.subset subset_closure)
    (cap_frontier_jordan hC) hf.continuousOn hfn h0 (Complex.exp_log (hfn 0 h0))
  have hd : DifferentiableOn ℂ L U := by
    intro z hz
    exact (differentiableAt_of_exp_eq C.inside.isOpen
      ((differentiable_const _).mul (differentiable_id.sub_const _)).differentiableOn
      (hLc.mono subset_closure) (fun z hz=>hLe z (subset_closure hz)) hz).differentiableWithinAt
  have hreal (x : ℝ) : 0<(f x).re := by
    simpa [f,Complex.mul_re] using ha
  let A (x : ℝ) := (L x).im-(Complex.log (f x)).im
  have hX (x : ℝ) (hx : x∈C.flat) : (x:ℂ)∈K := N4_1.cap_real_mem_closure hC hx
  have hAc : ContinuousOn A C.flat := by
    apply (Complex.continuous_im.comp_continuousOn
      (hLc.comp continuous_ofReal.continuousOn hX)).sub
    exact Complex.continuous_im.comp_continuousOn
      (fun x hx=>(Complex.continuousAt_clog (Complex.mem_slitPlane_iff.2
        (Or.inl (hreal x)))).comp_continuousWithinAt
          ((hf.comp continuous_ofReal).continuousOn x hx))
  have hAT : MapsTo A C.flat N4_5.TT := by
    intro x hx
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      ((hLe x (hX x hx)).trans (Complex.exp_log (hfn x (hX x hx))).symm)
    have hi := congrArg Complex.im hn
    simp [Complex.mul_im] at hi
    have he : A x=(n:ℝ)*(2*π) := by dsimp [A];linarith
    rw [he]
    exact N4_5.mem_TT n
  refine ⟨hLc,hd,hLe,?_⟩
  intro x hx
  have h0flat : (0:ℝ)∈C.flat := ⟨hC.1.le,hC.2.1.le⟩
  have hconst := isPreconnected_Icc.constant_of_mapsTo N4_5.isDiscrete_TT hAc hAT hx h0flat
  have hA0 : A 0=0 := by simp [A,hL0]
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    ((hLe x (hX x hx)).trans (Complex.exp_log (hfn x (hX x hx))).symm)
  have hi := congrArg Complex.im hn
  simp [Complex.mul_im] at hi
  rw [hA0] at hconst
  have hm : (n:ℝ)*(2*π)=0 := by dsimp [A] at hconst;linarith
  have hn0 : n=0 := by
    exact_mod_cast (mul_eq_zero.1 hm).resolve_right (by positivity : (2*π:ℝ)≠0)
  simpa [hn0] using hn

end IGBlueprint.Lib.N25_6
