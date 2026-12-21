import IGBlueprint.Lib.N3_2CombinedComplexFlow
import InteractingSLE.Spec.Zhan.TargetChangeProcessPullFlow

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory Complex
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.Zhan.Retarget

/-- The actual moving Möbius normalization transfers every surviving
uncentered flow point to the ordinary centered Loewner equation in
the combined physical capacity. The original speed can vary with time. -/
theorem combined_forward_flow {A J O : ℝ→ℝ} {Z : ℝ→ℂ} {S : ℝ}
    (hS : 0≤S) (hA : ContinuousOn A (Icc 0 S))
    (hJ : ContinuousOn J (Icc 0 S)) (hJp : ∀ t∈Icc 0 S,0<J t)
    (hO : ContinuousOn O (Icc 0 S)) (hAO : ∀ t∈Icc 0 S,A t<O t)
    (hZ : ContinuousOn Z (Icc 0 S)) (hZi : ∀ t∈Icc 0 S,0<(Z t).im)
    (hOd : ∀ t∈Ioc 0 S,HasDerivWithinAt O (2*J t^2/(O t-A t)) (Icc 0 S) t)
    (hZd : ∀ t∈Icc 0 S,HasDerivWithinAt Z (2*(J t:ℂ)^2/(Z t-A t)) (Icc 0 S) t) :
    let α := combinedRetargetAlpha A J O
    let β := combinedRetargetBeta A J O
    let v t := (α t*J t/(O t-A t)^2)^2
    let D t := β t+α t/(O t-A t)
    let G t := (β t:ℂ)+(α t:ℂ)/((O t:ℂ)-Z t)
    IsForwardSol (fun r=>D (invClk v r)) (G 0) (clk v S)
      (fun r=>G (invClk v r)-(D (invClk v r):ℂ)) := by
  intro α β v D G
  obtain ⟨hαp,hαc,hβc,_,_,hαd,hβd⟩ := combined_retarget_coefficients hS hA hJ hO hAO
  have hg (t : ℝ) (ht : t∈Icc 0 S) : O t-A t≠0 := (sub_pos.2 (hAO t ht)).ne'
  have hv : IsRate v S := ⟨hS,((hαc.mul hJ).div ((hO.sub hA).pow 2)
      fun t ht=>pow_ne_zero 2 (hg t ht)).pow 2,
      fun t ht=>sq_pos_of_pos (div_pos (mul_pos (hαp t) (hJp t ht)) (sq_pos_of_ne_zero (hg t ht)))⟩
  have hPole (t : ℝ) (ht : t∈Icc 0 S) : (O t:ℂ)-Z t≠0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    linarith [hZi t ht]
  have hAc (t : ℝ) (ht : t∈Icc 0 S) : Z t≠(A t:ℂ) := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    linarith [hZi t ht]
  have hDc : ContinuousOn D (Icc 0 S) := hβc.add (hαc.div (hO.sub hA) hg)
  have hGc : ContinuousOn G (Icc 0 S) := (Complex.continuous_ofReal.comp_continuousOn hβc).add
    ((Complex.continuous_ofReal.comp_continuousOn hαc).div
      ((Complex.continuous_ofReal.comp_continuousOn hO).sub hZ) hPole)
  let F t := G t-(D t:ℂ)
  have hFc : ContinuousOn F (Icc 0 S) := hGc.sub (Complex.continuous_ofReal.comp_continuousOn hDc)
  have hFn (t : ℝ) (ht : t∈Icc 0 S) : F t≠0 := by
    have hi := combined_retarget_im (β:=β t) (O:=O t) (hαp t) (hZi t ht)
    intro h
    have hh := congrArg Complex.im h
    simp [F,G] at hh
    linarith
  have hf : ContinuousOn (fun t=>(v t:ℂ)*(2/F t)) (Icc 0 S) :=
    (Complex.continuous_ofReal.comp_continuousOn hv.cont).mul (continuousOn_const.div hFc hFn)
  have hGd (t : ℝ) (htp : t∈Ioc 0 S) :
      HasDerivWithinAt G ((v t:ℂ)*(2/F t)) (Icc 0 S) t := by
    have ht := Ioc_subset_Icc_self htp
    have hd := (hβd t ht).ofReal_comp.add
      ((hαd t ht).ofReal_comp.mul (((hOd t htp).ofReal_comp.sub (hZd t ht)).inv (hPole t ht)))
    have he : G=fun s=>(β s:ℂ)+(α s:ℂ)*((O s:ℂ)-Z s)⁻¹ := by
      funext s; simp [G,div_eq_mul_inv]
    rw [he]
    apply hd.congr_deriv
    have hh := combined_complex_velocity (hAO t ht).ne (hAc t ht)
      (fun h=>hPole t ht (sub_eq_zero.2 h.symm)) (hαp t).ne'
    dsimp [F,G,D,v] at *
    push_cast at *
    simp only [div_eq_mul_inv] at *
    ring_nf at hh ⊢
    linear_combination hh
  have hFlow (s : ℝ) (hs : s∈Icc 0 S) :
      G s=G 0+∫ t in (0:ℝ)..s,(v t:ℂ)*(2/F t) := by
    have hsub : Icc 0 s⊆Icc 0 S := Icc_subset_Icc_right hs.2
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 (hGc.mono hsub)
      (fun t ht=>(hGd t ⟨ht.1,ht.2.le.trans hs.2⟩).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hs.2))) ((hf.mono hsub).intervalIntegrable_of_Icc hs.1)
    rw [he];ring
  have hMaps : MapsTo (invClk v) (Icc 0 (clk v S)) (Icc 0 S) := fun _ hr=>hv.invClk_mem hr
  refine ⟨hFc.comp hv.continuousOn_invClk hMaps,fun r hr=>⟨hFn _ (hMaps hr),?_⟩⟩
  let s := invClk v r
  have hs := hMaps hr
  have hclk : clk v s=r := hv.clk_invClk hr
  have he := (hv.mono hs.1 hs.2).integral_clk_eq_complex (fun u=>2/F (invClk v u))
  rw [hclk] at he
  have hEq : (∫ t in (0:ℝ)..s,(v t:ℂ)*(2/F (invClk v (clk v t))))=
      ∫ t in (0:ℝ)..s,(v t:ℂ)*(2/F t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.1] at ht
    rw [hv.invClk_clk ⟨ht.1,ht.2.trans hs.2⟩]
  rw [hEq] at he
  change G s-(D s:ℂ)=G 0-(D s:ℂ)+∫ u in (0:ℝ)..r,2/F (invClk v u)
  rw [he,hFlow s hs]
  ring

end IGBlueprint.Lib.N3_2
