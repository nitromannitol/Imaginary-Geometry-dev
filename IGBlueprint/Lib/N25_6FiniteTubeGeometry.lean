import IGBlueprint.Lib.N25_6TubeFinitePath
import IGBlueprint.Lib.N25_6TerminalLaunch
import IGBlueprint.Lib.N25_6LaunchReflection

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper N21_3 N5_4

/-- Centered physical and reciprocal charts in the same finite
two-ended coordinate. -/
def tubeFinitePhys {e : PlaneRay} {s : ℝ} {z : ℂ} {x : ℝ} (T : TerminalTube e s z x) (v : ℂ) : ℂ :=
  localCoord (T.F∘ψ 1) v-z

def tubeFiniteDisk {e : PlaneRay} {s : ℝ} {z : ℂ} {x : ℝ} (T : TerminalTube e s z x) : ℂ→ℂ :=
  localCoord (T.G∘ψ 1)

theorem tube_finite_geometry {e : PlaneRay} {s : ℝ} {z : ℂ} {x : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s)) (T : TerminalTube e s z x)
    {U A : Window} (hRes : points A=points U\e.trace s)
    (hU : points U={w:ℂ|w+z∈H}) (hKU : e.trace s⊆points U) :
    let f:=tubeFinitePhys T
    let g:=tubeFiniteDisk T
    DifferentiableOn ℂ f H∧InjOn f H∧MapsTo f H (points A)∧
      DifferentiableOn ℂ g H∧InjOn g H∧MapsTo g H puncDisc∧ContinuousOn g Hbar∧
      g 0=cis (-e.U s)∧
      EqOn g (e.jCoord s∘f) H∧
      f 0=e.η s∧f 1=(x:ℂ)-z∧
      ∃ R>(0:ℝ),
        (∀ t∈Ioo (-R) R,f t∈e.trace s∧
          Tendsto f (𝓝[H] (t:ℂ)) (𝓝 (f t)))∧
        ContinuousOn f (H∪(Complex.ofReal '' Ioo (-R) R))∧
        MapsTo f (H∪(Complex.ofReal '' Ioo (-R) R)) (points U)∧
        (∀ t∈Ioo (-R) R,‖g t‖=1)∧
        (∀ u∈H∪(Complex.ofReal '' Ioo (-R) R),f u=localCoord (e.inv s) (g u))∧
        ∃ Gd : ℂ→ℂ,DifferentiableOn ℂ Gd (ball 0 R)∧
          EqOn Gd g (ball 0 R∩H)∧
          (∀ w∈ball 0 R,w.im=0→‖Gd w‖=1)∧Gd 0=cis (-e.U s) := by
  intro f g
  obtain ⟨hpH,hpi,hpd,hpLift⟩:=poleReceive_spec
  let g₀:=localCoord T.G
  have hgE : EqOn g (g₀∘poleReceive) H:=by
    intro v hv
    change value (T.G (ψ 1 (pt v)))=_
    rw [pole_mobius_pt hv];rfl
  have hgd : DifferentiableOn ℂ g H := (T.conformal.1.comp hpd hpH).congr hgE
  have hgi : InjOn g H := (T.conformal.2.injOn.comp hpi hpH).congr hgE.symm
  have hgm : MapsTo g H puncDisc:= ((T.conformal.2.mapsTo.mono_right T.punctured).comp hpH).congr hgE.symm
  have hGpath (v:ℂ) (hv:v∈Hbar) : ψ 1 (pt v)∈closure half:=
    ψ_closure 1 (N1_1.pt_mem_cl hv)
  have hGfin (u:Sph) (hu:u∈closure half) : T.G u≠pole := by
    obtain ⟨v,hv,heq⟩:=T.closureImage ▸ mem_image_of_mem T.G hu
    exact fun h=>pt_ne_pole _ (heq.trans h)
  have hgc : ContinuousOn g Hbar := by
    intro v hv
    have h := T.continuous.comp ((continuous_ψ 1).comp OnePoint.continuous_coe).continuousOn hGpath v hv
    exact ContinuousAt.comp_continuousWithinAt (f:=fun w:ℂ=>T.G (ψ 1 (pt w))) (x:=v)
      (N4_5.continuousAt_value (hGfin _ (hGpath v hv))) h
  have hg0 : g 0=cis (-e.U s) := by
    change value (T.G (ψ 1 (pt 0)))=_
    rw [ψ_zero,T.launch];rfl
  have hfE : EqOn f (localCoord (e.inv s)∘g) H:=by
    intro v hv
    change value (T.F (ψ 1 (pt v)))-z=_
    rw [pole_mobius_pt hv]
    have hh:=T.physicalCoord _ (hpH hv)
    change value (T.F (pt (poleReceive v)))=chart (e.inv s) (g₀ (poleReceive v))+z at hh
    rw [hh,add_sub_cancel_right]
    change _=localCoord (e.inv s) (g v)
    rw [hgE hv]
    rfl
  have hfd : DifferentiableOn ℂ f H :=
    ((isConformalBijection_chart he).1.comp hgd hgm).congr hfE
  have hfi : InjOn f H := ((isConformalBijection_chart he).2.injOn.comp hgi hgm).congr hfE.symm
  have hfm : MapsTo f H (points A) := by
    intro v hv
    have hF := T.upper (mem_image_of_mem T.F (ψ_half 1 (mem_image_of_mem pt hv)))
    obtain ⟨w,hw,hwEq⟩:=hF.1
    have hfVal : f v+z=w:=by
      change value (T.F (ψ 1 (pt v)))-z+z=w
      rw [sub_add_cancel,←hwEq];rfl
    rw [hRes]
    refine ⟨by rw [hU];change f v+z∈H;rw [hfVal];exact hw,?_⟩
    intro h
    apply hF.2
    refine ⟨pt (f v),⟨_,h,rfl⟩,?_⟩
    change pt (f v+z)=T.F (ψ 1 (pt v))
    rw [hfVal,hwEq]
  have hgEq : EqOn g (e.jCoord s∘f) H:=by
    intro v hv
    rw [Function.comp_apply,hfE hv]
    exact (jCoord_chart he (hgm hv)).symm
  have hf0 : f 0=e.η s:=by
    change value (T.F (ψ 1 (pt 0)))-z=e.η s
    rw [ψ_zero,T.chord.2.1]
    change e.η s+z-z=e.η s
    ring
  have hf1 : f 1=(x:ℂ)-z:=by
    change value (T.F (ψ 1 (realPt 1)))-z=_
    rw [finite_mobius_one,T.chord.2.2];rfl
  have hRealNear : ∀ᶠ t:ℝ in 𝓝 (0:ℝ),poleReceive (t:ℂ)=((t/(1-t):ℝ):ℂ)∧
      ψ 1 (realPt t)=realPt (t/(1-t)) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : -(1/2:ℝ)<0) (by norm_num : (0:ℝ)<1/2)] with t ht
    have hn : denom (-1) (t:ℂ)≠0:=by
      unfold denom
      have hh : (1:ℝ)+(-1)*t≠0:=by linarith [ht.2]
      exact_mod_cast hh
    exact ⟨by simp [poleReceive,Complex.ofReal_div,Complex.ofReal_sub],
      by simpa [poleReceive,denom,realPt,Complex.ofReal_div,Complex.ofReal_sub,sub_eq_add_neg] using ψ_neg_pt (y:=-1) hn⟩
  have htend : Tendsto (fun t:ℝ=>t/(1-t)) (𝓝 0) (𝓝 0):=by
    have h : ContinuousAt (fun t:ℝ=>t/(1-t)) 0 :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    simpa using h.tendsto
  have hBanks : ∀ᶠ t:ℝ in 𝓝 (0:ℝ),f t∈e.trace s∧‖g t‖=1∧
      T.F (ψ 1 (realPt t))∈translate z '' (pt '' e.trace s) := by
    filter_upwards [hRealNear,htend.eventually T.oldBank,htend.eventually T.roundBank] with t ht hOld hRound
    obtain ⟨w,⟨v,hv,rfl⟩,heq⟩:=hOld
    have hfval : f t=v:=by
      change value (T.F (ψ 1 (realPt t)))-z=v
      rw [ht.2,←heq]
      change v+z-z=v
      ring
    refine ⟨hfval.symm ▸ hv,?_,?_⟩
    · change ‖value (T.G (ψ 1 (realPt t)))‖=1
      rw [ht.2]
      exact hRound
    · rw [ht.2]
      exact ⟨pt v,⟨v,hv,rfl⟩,heq⟩
  obtain ⟨R,hR,hBanks'⟩:=Metric.eventually_nhds_iff.1 hBanks
  let S:=H∪(Complex.ofReal '' Ioo (-R) R)
  have hSbar : S⊆Hbar:=by rintro v (h|⟨t,ht,rfl⟩);exact le_of_lt (show 0<v.im from h);simp [Hbar]
  have hBank (t:ℝ) (ht:t∈Ioo (-R) R) := hBanks' (show dist t 0<R by rw [Real.dist_eq,sub_zero,abs_lt];exact ht)
  have hPfin (v:ℂ) (hv:v∈S) : T.F (ψ 1 (pt v))≠pole := by
    rcases hv with hv|⟨t,ht,rfl⟩
    · exact fun h=>N17_2Comp.pole_not_mem_half (h ▸ (T.upper (mem_image_of_mem T.F (ψ_half 1 (mem_image_of_mem pt hv)))).1)
    · obtain ⟨w,⟨v,hv,rfl⟩,heq⟩:=(hBank t ht).2.2
      change T.F (ψ 1 (realPt t))≠pole
      rw [←heq]
      exact pt_ne_pole _
  have hfc : ContinuousOn f S := by
    intro v hv
    have h := T.chord.1.2.comp ((continuous_ψ 1).comp OnePoint.continuous_coe).continuousOn
      (fun u hu=>hGpath u (hSbar hu)) v hv
    exact (ContinuousAt.comp_continuousWithinAt (f:=fun w:ℂ=>T.F (ψ 1 (pt w))) (x:=v)
      (N4_5.continuousAt_value (hPfin v hv)) h).sub continuousWithinAt_const
  have hSmap : MapsTo f S (points U) := by
    rintro _ (h|⟨t,ht,rfl⟩)
    · have hAU : points A⊆points U:=by rw [hRes];exact diff_subset
      exact hAU (hfm h)
    · exact hKU (hBank t ht).1
  have hPhys (v:ℂ) (hv:v∈S) : f v=localCoord (e.inv s) (g v) := by
    change value (T.F (ψ 1 (pt v)))-z=_
    have hGval := (N4_5.pt_value' (hGfin _ (hGpath v (hSbar hv)))).symm
    rw [T.physical,Function.comp_apply,Function.comp_apply,hGval]
    have hne : e.inv s (pt (g v))≠pole:=by
      intro h
      exact hPfin v hv (by
        rw [T.physical,Function.comp_apply,Function.comp_apply,hGval]
        change translate z (e.inv s (pt (g v)))=pole
        rw [h];rfl)
    obtain ⟨w,hw⟩:=OnePoint.ne_infty_iff_exists.1 hne
    change value (translate z (e.inv s (pt (g v))))-z=value (e.inv s (pt (g v)))
    rw [←hw]
    change w+z-z=w
    ring
  have hRound : ∀ t:ℝ,(t:ℂ)∈ball 0 R→Tendsto (fun z=>‖g z‖) (𝓝[H] (t:ℂ)) (𝓝 1) := by
    intro t ht
    have hh := (hgc t (by simp [Hbar])).tendsto.mono_left (nhdsWithin_mono _ fun w (h:w∈H)=>le_of_lt (show 0<w.im from h))
    have hn := (hBank t (by simpa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_lt] using ht)).2.1
    have h2:=(continuous_norm.tendsto _).comp hh
    rw [hn] at h2
    exact h2
  obtain ⟨Gd,hGd,hGde,hGdr,_,_,_⟩:=round_launch_reflection hR
    (hgd.mono inter_subset_right) (hgi.mono inter_subset_right)
    (fun v hv=>(hgm hv.2).1) (fun v hv=>(hgm hv.2).2) hRound
  have hGd0 : Gd 0=g 0 := by
    haveI : NeBot (𝓝[H] (0:ℂ)):=mem_closure_iff_nhdsWithin_neBot.1 (by change (0:ℂ)∈closure QuantumZipper.H;rw [InteractingSLE.closure_H];simp [Hbar])
    apply tendsto_nhds_unique _ ((hgc 0 (by simp [Hbar])).tendsto.mono_left (nhdsWithin_mono _ fun w (h:w∈H)=>le_of_lt (show 0<w.im from h)))
    refine ((hGd.continuousOn.continuousAt (ball_mem_nhds _ hR)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds _ hR)] with w hw hb
    exact hGde ⟨hb,hw⟩
  refine ⟨hfd,hfi,hfm,hgd,hgi,hgm,hgc,hg0,hgEq,hf0,hf1,R,hR,?_,hfc,hSmap,fun t ht=>(hBank t ht).2.1,hPhys,
    Gd,hGd,hGde,hGdr,hGd0.trans hg0⟩
  intro t ht
  exact ⟨(hBank t ht).1,(hfc t (Or.inr ⟨t,ht,rfl⟩)).tendsto.mono_left
    (nhdsWithin_mono _ fun _ h=>Or.inl h)⟩

end IGBlueprint.Lib.N25_6
