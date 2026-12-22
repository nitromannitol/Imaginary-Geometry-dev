import IGBlueprint.Lib.N25_6LaunchReflection
import IGBlueprint.Lib.N4_6ReflectedInverse

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper.CA

/-- At a reflected circular access, the inverse of a fixed disk-to-
half-plane coordinate has the actual real boundary limit. The common
interior inverse is independent of which old bank is being examined. -/
theorem circle_bank_inverse_limit {g G : ℂ→ℂ} (hgi : InjOn g H)
    (hgm : MapsTo g H (ball 0 1)) {x r : ℝ} (hr : 0<r)
    (hG : DifferentiableOn ℂ G (ball (x:ℂ) r))
    (hGe : EqOn G g (ball (x:ℂ) r∩H))
    (hGr : ∀ w∈ball (x:ℂ) r,w.im=0→‖G w‖=1) {p : ℂ} (hp : ‖p‖=1) (hGp : G x=p) :
    let q:=fun w=>cayleyInv (-conj p*g w)
    Tendsto (Function.invFunOn q H) (𝓝[H] (0:ℂ)) (𝓝 (x:ℂ)) := by
  intro q
  let b:=-conj p
  have hb : ‖b‖=1:=by simp [b,hp]
  have hbn : b≠0:=norm_ne_zero_iff.1 (by rw [hb];norm_num)
  have hbp : b*p= -1 := by
    dsimp [b]
    rw [neg_mul,mul_comm (conj p) p,mul_conj',hp]
    norm_num
  have hn (w:ℂ) (hw:w∈H) : b*g w≠1 := by
    intro he
    have hh:=congrArg norm he
    rw [norm_mul,hb,one_mul,norm_one] at hh
    exact (mem_ball_zero_iff.1 (hgm hw)).ne hh
  have hqi : InjOn q H := by
    intro v hv w hw he
    apply hgi hv hw
    have h:=congrArg cayley he
    change cayley (cayleyInv (b*g v))=cayley (cayleyInv (b*g w)) at h
    rw [cayley_cayleyInv (hn v hv),cayley_cayleyInv (hn w hw)] at h
    exact mul_left_cancel₀ hbn h
  let F:=fun w=>cayleyInv (b*G w)
  have hF0 : F x=0:=by simp [F,hGp,hbp,cayleyInv]
  obtain ⟨d,hd,hden⟩:=Metric.eventually_nhds_iff.1
    (((hG.continuousOn.continuousAt (ball_mem_nhds _ hr)).const_mul b).eventually_ne (by rw [hGp,hbp];norm_num : b*G x≠1))
  let ε:=min d r/2
  have hε : 0<ε:=by positivity
  have hεr : ε≤r:=by dsimp [ε];linarith [min_le_right d r]
  have hεd : ε≤d:=by dsimp [ε];linarith [min_le_left d r]
  have hsub:=ball_subset_ball (x:=(x:ℂ)) hεr
  have hFd : DifferentiableOn ℂ F (ball (x:ℂ) ε):=fun w hw=>
    (DifferentiableAt.comp (g:=cayleyInv) (f:=fun y=>b*G y) w (differentiableAt_cayleyInv (hden (ball_subset_ball hεd hw)))
      ((hG.differentiableAt (isOpen_ball.mem_nhds (hsub hw))).const_mul b)).differentiableWithinAt
  have hFe : EqOn F q (ball (x:ℂ) ε∩H):=fun w hw=>by dsimp [F,q,b];rw [hGe ⟨hsub hw.1,hw.2⟩]
  have hFr (w:ℂ) (hw:w∈ball (x:ℂ) ε) (hi:w.im=0) : (F w).im=0 := by
    have he : ‖b*G w‖=1:=by rw [norm_mul,hb,hGr _ (hsub hw) hi,mul_one]
    dsimp [F]
    rw [im_cayleyInv,he]
    norm_num
  have hFm : MapsTo F (ball (x:ℂ) ε∩H) H:=by
    intro w hw
    rw [hFe hw]
    apply cayleyInv_mem_H
    rw [mem_ball_zero_iff,norm_mul,hb,one_mul]
    exact mem_ball_zero_iff.1 (hgm hw.2)
  have hFi : InjOn F (ball (x:ℂ) ε∩H):=fun w hw z hz he=>
    hqi hw.2 hz.2 ((hFe hw).symm.trans (he.trans (hFe hz)))
  have hP (w:ℂ) (hw:w∈ball (x:ℂ) ε∩H) : Function.invFunOn q H (F w)=w := by
    rw [hFe hw]
    exact hqi.leftInvOn_invFunOn hw.2
  obtain ⟨δ,hδ,V,hVd,hV₀,hVe,_,_⟩:=N4_6ReflectedInverse.reflected_inverse hε hFd hFr hFm hFi hP
  rw [hF0] at hV₀ hVe hVd
  have hlim : Tendsto V (𝓝[H] (0:ℂ)) (𝓝 (x:ℂ)) := by
    rw [←hV₀]
    exact (hVd.continuousOn.continuousAt (ball_mem_nhds _ hδ)).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds _ hδ)] with w hw hwB
  exact hVe ⟨hwB,hw⟩

/-- Distinct genuinely reflected bank points cannot have the same
unit-circle value, since they would have the same single upper-side
inverse limit. -/
theorem circle_bank_injective {g G J : ℂ→ℂ} (hgi : InjOn g H) (hgm : MapsTo g H (ball 0 1))
    {x y r d : ℝ} (hr : 0<r) (hd : 0<d)
    (hG : DifferentiableOn ℂ G (ball (x:ℂ) r)) (hJ : DifferentiableOn ℂ J (ball (y:ℂ) d))
    (hGe : EqOn G g (ball (x:ℂ) r∩H)) (hJe : EqOn J g (ball (y:ℂ) d∩H))
    (hGr : ∀ w∈ball (x:ℂ) r,w.im=0→‖G w‖=1)
    (hJr : ∀ w∈ball (y:ℂ) d,w.im=0→‖J w‖=1)
    (he : G x=J y) : x=y := by
  letI : NeBot (𝓝[H] (0:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 (by rw [show closure H=QuantumZipper.Hbar from QuantumZipper.CA.Car.closure_H_eq_Hbar];simp [QuantumZipper.Hbar])
  have hp:=hGr _ (mem_ball_self hr) (by simp)
  have hx:=circle_bank_inverse_limit hgi hgm hr hG hGe hGr hp rfl
  have hy:=circle_bank_inverse_limit hgi hgm hd hJ hJe hJr hp he.symm
  exact Complex.ofReal_injective (tendsto_nhds_unique hx hy)

end IGBlueprint.Lib.N25_6
