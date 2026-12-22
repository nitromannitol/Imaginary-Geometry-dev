import IGBlueprint.Lib.N5_4ChartCollar
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N25_6FixedTubeFamily
import IGBlueprint.Lib.N25_6ReceiverMobius
import IGBlueprint.Lib.N25_6FiniteChartLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped unitInterval
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_3

/-- The finite receiving coordinate is the globally defined Möbius
map which carries the old infinity to the real point 1. -/
theorem finite_mobius_pole : ψ (-1) pole=realPt 1 := by
  change exchange (translate ((-1:ℝ):ℂ) (exchange pole))=realPt 1
  rw [N17_2Ends.exchange_pole]
  change exchange (pt (0+((-1:ℝ):ℂ)))=_
  rw [zero_add,show (((-1:ℝ)):ℂ)=-1 by norm_num,N17_2Raw.exchange_pt (by norm_num : (-1:ℂ)≠0)]
  norm_num [realPt]

theorem finite_mobius_one : ψ 1 (realPt 1)=pole := by
  rw [←finite_mobius_pole]
  simpa using ψ_cancel (-1) pole

theorem pole_mobius_pt {v : ℂ} (hv : v∈H) : ψ 1 (pt v)=pt (poleReceive v) := by
  have hn : denom (-1) v≠0:=by
    intro h
    have hh:=congrArg Complex.im h
    simp [denom] at hh
    linarith [show 0<v.im from hv]
  simpa [poleReceive,denom,sub_eq_add_neg] using (ψ_neg_pt (y:=-1) hn)

/-- The complete physical crossing in one fixed reciprocal tube has
a continuous injective finite-coordinate path. Its launch and
receiving endpoints are the actual points 0 and 1. -/
theorem tube_finite_path {e : PlaneRay} {s : ℝ} {z : ℂ} {x : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s)) (T : TerminalTube e s z x)
    {η : ℝ→ℂ} (hηc : ContinuousOn η (Icc 0 1)) (hηi : InjOn η (Icc 0 1))
    (hη₀ : η 0=e.η s) (hη₁ : η 1+z=(x:ℂ))
    (hηExt : MapsTo η (Ioc 0 1) (e.exterior s))
    (hηH : ∀ u∈Ioo 0 1,-z.im<(η u).im)
    (hFront : ∀ w∈e.trace s,-z.im<w.im)
    (hLaunch : Tendsto (e.jCoord s∘η) (𝓝[>] (0:ℝ)) (𝓝 (cis (-e.U s))))
    (hTail : ∀ u∈Ioo 0 1,e.jCoord s (η u)∈T.V) :
    let p:=cis (-e.U s)
    let v (u:ℝ):=if u=0 then p else e.jCoord s (η u)
    let F:=T.F∘ψ 1
    let G:=T.G∘ψ 1
    ∃ path : ℝ→Sph,ContinuousOn path unitInterval∧InjOn path unitInterval∧
      path 0=pt 0∧path 1=realPt 1∧MapsTo path (Ioo 0 1) half∧
      (∀ u∈unitInterval,G (path u)=pt (v u))∧
      (∀ u∈unitInterval,F (path u)=pt (η u+z)) := by
  intro p v F G
  have hp : ‖p‖=1:=by
    change ‖cis (-e.U s)‖=1
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I _
  have hx : η 1=(x:ℂ)-z:=by rw [←hη₁,add_sub_cancel_right]
  have hηim : (η 1).im= -z.im:=by have hh:=congrArg Complex.im hη₁;simp at hh;linarith
  obtain ⟨D,_,_,_,_,hD⟩:=reciprocal_obstacle he (lowerHemisphere_compact (-z.im))
    (lowerHemisphere_connected (-z.im)) (lowerHemisphere_exterior hFront)
    (pole_mem_lowerHemisphere (-z.im))
  obtain ⟨hvc,hvi,hV₀,hV₁,_,_,_,_⟩:=
    reciprocal_crosscut he hp hηc hηi hηExt hηH hηim hLaunch hD
  let K:=closure half
  let J:=InverseOn T.G K
  have hJc : ContinuousOn J (T.G '' K):=
    N14_1.continuousOn_inverseOn isClosed_closure.isCompact T.continuous T.injective
  have hImage (u:ℝ) (hu:u∈unitInterval) : pt (v u)∈T.G '' K := by
    rcases hu.1.eq_or_lt with h0|h0
    · rw [←h0,show v 0=p from hV₀]
      exact ⟨pt 0,N1_1.pt_mem_cl (by simp),T.launch⟩
    rcases hu.2.eq_or_lt with h1|h1
    · rw [h1,show v 1=e.jCoord s (η 1) from hV₁,hx]
      exact ⟨pole,N4_5.pole_mem_closure_half,T.receive⟩
    · rw [T.closureImage]
      exact ⟨v u,subset_closure (by simpa [v,h0.ne'] using hTail u ⟨h0,h1⟩),rfl⟩
  have hJSpec (u:ℝ) (hu:u∈unitInterval) := N14_1.inverseOn_spec (hImage u hu)
  have hJ0 : J (pt (v 0))=pt 0 :=
    T.injective (hJSpec 0 (by norm_num)).1 (N1_1.pt_mem_cl (by simp))
      ((hJSpec 0 (by norm_num)).2.trans (by rw [show v 0=p from hV₀,T.launch]))
  have hJ1 : J (pt (v 1))=pole :=
    T.injective (hJSpec 1 (by norm_num)).1 N4_5.pole_mem_closure_half
      ((hJSpec 1 (by norm_num)).2.trans (by rw [show v 1=e.jCoord s (η 1) from hV₁,hx,T.receive]))
  let path (u:ℝ):=ψ (-1) (J (pt (v u)))
  have hPathC : ContinuousOn path unitInterval:=
    (continuous_ψ (-1)).comp_continuousOn (hJc.comp
      (OnePoint.continuous_coe.comp_continuousOn hvc) hImage)
  have hPathI : InjOn path unitInterval:=by
    intro u hu w hw heq
    have he' := injective_ψ _ heq
    have hh:=congrArg T.G he'
    rw [(hJSpec u hu).2,(hJSpec w hw).2] at hh
    exact hvi hu hw (pt_injective hh)
  have hPath₀ : path 0=pt 0:=by
    change ψ (-1) (J (pt (v 0)))=pt 0
    rw [hJ0,ψ_zero]
  have hPath₁ : path 1=realPt 1:=by
    change ψ (-1) (J (pt (v 1)))=realPt 1
    rw [hJ1,finite_mobius_pole]
  have hPathH : MapsTo path (Ioo 0 1) half := by
    intro u hu
    have huv : v u∈T.V:=by simpa [v,hu.1.ne'] using hTail u hu
    obtain ⟨w,hw,hwe⟩:=T.conformal.2.surjOn huv
    have hW : T.G (pt w)=pt (v u) := by
      have hC := (N5_4.coord_on_closed_half T.continuous T.injective T.closureImage).1 w (le_of_lt (show 0<w.im from hw))
      rw [hC,hwe]
    have hJw : J (pt (v u))=pt w:=T.injective
      (hJSpec u (Ioo_subset_Icc_self hu)).1 (subset_closure (mem_image_of_mem pt hw))
      ((hJSpec u (Ioo_subset_Icc_self hu)).2.trans hW.symm)
    change ψ (-1) (J (pt (v u)))∈half
    rw [hJw]
    exact ψ_half (-1) (mem_image_of_mem pt hw)
  have hGpath (u:ℝ) (hu:u∈unitInterval) : G (path u)=pt (v u) := by
    change T.G (ψ 1 (ψ (-1) (J (pt (v u)))))=_
    rw [show ψ 1 (ψ (-1) (J (pt (v u))))=J (pt (v u)) from by simpa using ψ_cancel (-1) (J (pt (v u)))]
    exact (hJSpec u hu).2
  refine ⟨path,hPathC,hPathI,hPath₀,hPath₁,hPathH,hGpath,?_⟩
  intro u hu
  have hh := hGpath u hu
  change T.G (ψ 1 (path u))=pt (v u) at hh
  change T.F (ψ 1 (path u))=_
  rw [T.physical,Function.comp_apply,Function.comp_apply,hh]
  rcases hu.1.eq_or_lt with h0|h0
  · rw [←h0,show v 0=p from hV₀,hη₀,←T.launch]
    change (translate z∘e.inv s∘T.G) (pt 0)=pt (e.η s+z)
    rw [←T.physical]
    exact T.chord.2.1
  · have hP:=jCoord_mem he (hηExt ⟨h0,hu.2⟩)
    rw [show v u=e.jCoord s (η u) by simp [v,h0.ne'],chart_spec he hP,chart_jCoord he (hηExt ⟨h0,hu.2⟩)]
    rfl

end IGBlueprint.Lib.N25_6
