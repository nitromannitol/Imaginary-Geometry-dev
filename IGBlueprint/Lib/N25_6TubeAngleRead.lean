import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.N25_6TubeAnalyticPath
import IGBlueprint.Lib.N25_6TerminalFiniteRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped Real unitInterval
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper N21_3 N5_3LiftDivide

/-- The chart-free sampled read of any crossing in a fixed tube is
its full finite receiving derivative argument. This comparison is
performed along the actual path, with the reciprocal derivative
continued across both genuine analytic endpoint collars. -/
theorem tube_angle_read {e : PlaneRay} {s : ℝ} {z : ℂ} {x : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s)) (T : TerminalTube e s z x)
    {η : ℝ→ℂ} (hηc : ContinuousOn η unitInterval) (hηi : InjOn η unitInterval)
    (hη₀ : η 0=e.η s) (hη₁ : η 1+z=(x:ℂ))
    (hηExt : MapsTo η (Ioc 0 1) (e.exterior s))
    (hηH : ∀ u∈Ioo 0 1,-z.im<(η u).im)
    (hFront : ∀ w∈e.trace s,-z.im<w.im)
    (hLaunch : Tendsto (e.jCoord s∘η) (𝓝[>] (0:ℝ)) (𝓝 (cis (-e.U s))))
    (hTail : ∀ u∈Ioo 0 1,e.jCoord s (η u)∈T.V)
    {β δ θ : ℂ→ℝ} {a : ℝ} (hβ₁ : Tendsto β (𝓝[H] (1:ℂ)) (𝓝 a))
    (hδ : ContinuousOn δ H) (hδa : ∀ v∈H,ArgOf (δ v) (tubeFiniteDisk T v))
    (hθ : Lift H (tubeFiniteDisk T) θ)
    (hδ₀ : Tendsto δ (𝓝[H] (0:ℂ)) (𝓝 (-(e.U s))))
    (hθ₀ : Tendsto θ (𝓝[H] (0:ℂ)) (𝓝 (-(e.U s)+π/2)))
    (hβ : EqOn β (fun v=>exteriorPhase e s (tubeFinitePhys T v)-2*δ v+θ v) H)
    {U : Set ℂ} (hU : IsOpen U) (hUH : H⊆U) (h0U : (0:ℂ)∈U) (h1U : (1:ℂ)∈U)
    {G : ℂ→ℂ} (hG : DifferentiableOn ℂ G U)
    (hGe : EqOn G (tubeFiniteDisk T) H)
    (hG₀ : G 0=cis (-e.U s)) (hG₁ : G 1=e.jCoord s ((x:ℂ)-z))
    (hGa₀ : ArgOf (-(e.U s)+π/2) (deriv G 0))
    (hGa₁ : deriv G 1≠0)
    {R : ℝ} (hR : 0<R) {P : ℂ→ℂ} (hP : DifferentiableOn ℂ P (ball 1 R))
    (hPe : EqOn P (localCoord (T.F∘ψ 1)) (ball 1 R∩Hbar))
    (hPder : 0<(deriv P 1).re) (hPim : (deriv P 1).im=0) :
    let V (u:ℝ):=if u=0 then cis (-e.U s) else e.jCoord s (η u)
    terminalAngleRead (exteriorPhase e s ((x:ℂ)-z)) (-(e.U s)) V (fun u=>η u+z) x=a := by
  intro V
  have hx : η 1=(x:ℂ)-z:=by rw [←hη₁,add_sub_cancel_right]
  obtain ⟨path,hpc,hpi,hp0,hp1,hpH,hPathG,hPathF⟩:=
    tube_finite_path he T hηc hηi hη₀ hη₁ hηExt hηH hFront hLaunch hTail
  let γ (u:ℝ):=value (path u)
  have hγfin (u:ℝ) (hu:u∈unitInterval) : path u=pt (γ u) := by
    rcases hu.1.eq_or_lt with h0|h0
    · rw [←h0,hp0]
      change pt 0=pt (value (path 0))
      rw [hp0];rfl
    rcases hu.2.eq_or_lt with h1|h1
    · rw [h1,hp1]
      change realPt 1=pt (value (path 1))
      rw [hp1];rfl
    obtain ⟨v,hv,heq⟩:=hpH ⟨h0,h1⟩
    rw [←heq]
    change pt v=pt (value (path u))
    rw [←heq];rfl
  have hγc : ContinuousOn γ unitInterval := by
    intro u hu
    exact (N4_5.continuousAt_value (fun h=>pt_ne_pole _ ((hγfin u hu).symm.trans h))).comp_continuousWithinAt (hpc u hu)
  have hγi : InjOn γ unitInterval := fun u hu v hv h=>hpi hu hv (by rw [hγfin u hu,hγfin v hv,h])
  have hγ0 : γ 0=0:=congrArg value hp0
  have hγ1 : γ 1=1:=congrArg value hp1
  have hγH (u:ℝ) (hu:u∈Ioo 0 1) : γ u∈H := by
    have hh:=hpH hu
    rw [hγfin u (Ioo_subset_Icc_self hu)] at hh
    exact N1_1.pt_mem_half_iff.1 hh
  have hγU : MapsTo γ unitInterval U := by
    intro u hu
    rcases hu.1.eq_or_lt with h0|h0
    · rw [←h0,hγ0];exact h0U
    rcases hu.2.eq_or_lt with h1|h1
    · rw [h1,hγ1];exact h1U
    exact hUH (hγH u ⟨h0,h1⟩)
  have hVe : EqOn V (G∘γ) unitInterval := by
    intro u hu
    rcases hu.1.eq_or_lt with h0|h0
    · rw [←h0,Function.comp_apply,hγ0,hG₀];simp [V]
    rcases hu.2.eq_or_lt with h1|h1
    · rw [h1,Function.comp_apply,hγ1,hG₁,←hx];simp [V]
    · have hh:=congrArg value (hPathG u hu)
      rw [hγfin u hu] at hh
      change tubeFiniteDisk T (γ u)=V u at hh
      exact hh.symm.trans (hGe (hγH u ⟨h0,h1⟩)).symm
  have hVd (u:ℝ) (hu:u∈Ioc 0 1) : V u∈puncDisc := by
    simpa [V,hu.1.ne'] using jCoord_mem he (hηExt hu)
  have hV₀ : V 0=cis (-e.U s):=by simp [V]
  have hVn (u:ℝ) (hu:u∈unitInterval) : V u≠0 := by
    rcases hu.1.eq_or_lt with h0|h0
    · rw [←h0,hV₀];exact Complex.exp_ne_zero _
    · exact (hVd u ⟨h0,hu.2⟩).2
  have hVi : InjOn V unitInterval := by
    intro u hu v hv h
    rcases hu.1.eq_or_lt with rfl|h0 <;> rcases hv.1.eq_or_lt with rfl|h1
    · rfl
    · have hn:=mem_ball_zero_iff.1 (hVd v ⟨h1,hv.2⟩).1
      rw [←h,hV₀] at hn
      have hc : ∀ a:ℝ,‖cis a‖=1:=fun a=>by unfold cis;exact Complex.norm_exp_ofReal_mul_I a
      rw [hc] at hn;exact False.elim (lt_irrefl _ hn)
    · have hn:=mem_ball_zero_iff.1 (hVd u ⟨h0,hu.2⟩).1
      rw [h,hV₀] at hn
      have hc : ∀ a:ℝ,‖cis a‖=1:=fun a=>by unfold cis;exact Complex.norm_exp_ofReal_mul_I a
      rw [hc] at hn;exact False.elim (lt_irrefl _ hn)
    · apply hηi hu hv
      rw [show V u=e.jCoord s (η u) by simp [V,h0.ne'],
        show V v=e.jCoord s (η v) by simp [V,h1.ne']] at h
      rw [←chart_jCoord he (hηExt ⟨h0,hu.2⟩),←chart_jCoord he (hηExt ⟨h1,hv.2⟩),h]
  have hVc : ContinuousOn V unitInterval:=(hG.continuousOn.comp hγc hγU).congr hVe
  have hGderC : ContinuousOn (deriv G∘γ) unitInterval :=
    ((hG.analyticOnNhd hU).deriv.continuousOn.comp hγc hγU)
  have hGdn (u:ℝ) (hu:u∈unitInterval) : deriv G (γ u)≠0 := by
    rcases hu.1.eq_or_lt with h0|h0
    · rw [←h0,hγ0];exact hGa₀.1
    rcases hu.2.eq_or_lt with h1|h1
    · rw [h1,hγ1];exact hGa₁
    · rw [(eventuallyEq_of_mem (isOpen_H.mem_nhds (hγH u ⟨h0,h1⟩)) hGe).deriv_eq]
      exact (hθ.2 _ (hγH u ⟨h0,h1⟩)).1
  have hArg₀ : ArgOf (-(e.U s)) (V 0) := by
    rw [hV₀]
    simpa [cis,Complex.mul_im] using N4_5X.argOf_exp ((-(e.U s):ℝ)*Complex.I)
  obtain ⟨δp,hδp,hδp₀,hδpa⟩:=N5_3LiftBase.exists_arg_lift_convex (convex_Icc (0:ℝ) 1) hVc hVn
    (show (0:ℝ)∈unitInterval by norm_num) hArg₀
  obtain ⟨θp,hθp,hθp₀,hθpa⟩:=N5_3LiftBase.exists_arg_lift_convex (convex_Icc (0:ℝ) 1) hGderC hGdn
    (show (0:ℝ)∈unitInterval by norm_num) (by simpa [Function.comp_apply,hγ0] using hGa₀)
  classical
  let F (v:ℂ):=if v∈ball (1:ℂ) R then P v else localCoord (T.F∘ψ 1) v
  have hFball : EqOn F P (ball (1:ℂ) R):=fun v hv=>if_pos hv
  have hFd : DifferentiableOn ℂ F (ball (1:ℂ) R):=hP.congr hFball
  have hFη (u:ℝ) (hu:u∈unitInterval) : η u+z=F (γ u) := by
    have hh:=congrArg value (hPathF u hu)
    rw [hγfin u hu] at hh
    change localCoord (T.F∘ψ 1) (γ u)=η u+z at hh
    by_cases hb:γ u∈ball (1:ℂ) R
    · rw [hFball hb,hPe ⟨hb,?_⟩,hh]
      rcases hu.1.eq_or_lt with h0|h0
      · rw [←h0,hγ0];simp [Hbar]
      rcases hu.2.eq_or_lt with h1|h1
      · rw [h1,hγ1];simp [Hbar]
      exact le_of_lt (show 0<(γ u).im from hγH u ⟨h0,h1⟩)
    · change η u+z=(if γ u∈ball (1:ℂ) R then P (γ u) else localCoord (T.F∘ψ 1) (γ u))
      rw [if_neg hb,hh]
  have hFder : deriv F 1=deriv P 1:=
    (eventuallyEq_of_mem (ball_mem_nhds _ hR) hFball).deriv_eq
  have hRead := terminal_read_of_finite_chart hU isOpen_ball hG hFd hγc hγi hγU hγ0 hγ1 hγH
    hVe hVi hFη (fun u hu=>by rw [Complex.add_im];linarith [hηH u hu]) hη₁ (mem_ball_self hR)
    (hFder.symm ▸ hPder) (hFder.symm ▸ hPim) (W:= -e.U s) (C:=exteriorPhase e s ((x:ℂ)-z))
    (by rw [hV₀,(show ∀ a:ℝ,‖cis a‖=1 from fun a=>by unfold cis;exact Complex.norm_exp_ofReal_mul_I _)]) (fun u hu=>mem_ball_zero_iff.1 (hVd u hu).1)
    hδp hδpa hδp₀ hθp hθpa hθp₀
  have hγL (u : ℝ) (hu:u∈unitInterval) :
      Tendsto γ (𝓝[Ioo (0:ℝ) 1] u) (𝓝 (γ u)) :=
    (hγc u hu).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hγL₀ : Tendsto γ (𝓝[Ioo (0:ℝ) 1] 0) (𝓝[H] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa [hγ0] using hγL 0 (by norm_num),
      (eventually_mem_nhdsWithin (s:=Ioo (0:ℝ) 1) (a:=0)).mono hγH⟩
  have hγL₁ : Tendsto γ (𝓝[Ioo (0:ℝ) 1] 1) (𝓝[H] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa [hγ1] using hγL 1 (by norm_num),
      (eventually_mem_nhdsWithin (s:=Ioo (0:ℝ) 1) (a:=1)).mono hγH⟩
  have hcl : (0:ℝ)∈closure (Ioo (0:ℝ) 1):=by rw [closure_Ioo (show (0:ℝ)≠1 by norm_num)];norm_num
  have hδEq : EqOn δp (δ∘γ) (Ioo 0 1) := by
    apply arg_lifts_eq_at_boundary (convex_Ioo (0:ℝ) 1).isPreconnected hcl
      (hδp.mono Ioo_subset_Icc_self) (hδ.comp (hγc.mono Ioo_subset_Icc_self) hγH)
      (g:=V) (fun u hu=>hδpa u (Ioo_subset_Icc_self hu))
    · intro u hu
      have hh:=hVe (Ioo_subset_Icc_self hu)
      change V u=G (γ u) at hh
      rw [hh,hGe (hγH u hu)]
      exact hδa _ (hγH u hu)
    · exact (show Tendsto δp (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 (-e.U s)) by
        rw [←hδp₀]
        exact (hδp 0 (by norm_num)).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
    · exact hδ₀.comp hγL₀
  have hθEq : EqOn θp (θ∘γ) (Ioo 0 1) := by
    apply arg_lifts_eq_at_boundary (convex_Ioo (0:ℝ) 1).isPreconnected hcl
      (hθp.mono Ioo_subset_Icc_self) (hθ.1.comp (hγc.mono Ioo_subset_Icc_self) hγH)
      (g:=deriv G∘γ) (fun u hu=>hθpa u (Ioo_subset_Icc_self hu))
    · intro u hu
      change ArgOf (θ (γ u)) (deriv G (γ u))
      rw [(eventuallyEq_of_mem (isOpen_H.mem_nhds (hγH u hu)) hGe).deriv_eq]
      exact hθ.2 _ (hγH u hu)
    · exact (show Tendsto θp (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 (-e.U s+π/2)) by
        rw [←hθp₀]
        exact (hθp 0 (by norm_num)).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
    · exact hθ₀.comp hγL₀
  have hC : Tendsto (fun u=>exteriorPhase e s (η u))
      (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 (exteriorPhase e s ((x:ℂ)-z))) := by
    have hext : Tendsto η (𝓝[Ioo (0:ℝ) 1] 1) (𝓝[e.exterior s] ((x:ℂ)-z)) :=
      tendsto_nhdsWithin_iff.2 ⟨(by
        have h:=(hηc 1 (by norm_num)).tendsto.mono_left (nhdsWithin_mono (1:ℝ) (Ioo_subset_Icc_self (a:=(0:ℝ)) (b:=1)))
        simpa [hx] using h),
        (eventually_mem_nhdsWithin (s:=Ioo (0:ℝ) 1) (a:=1)).mono
          (fun u hu=>hηExt ⟨hu.1,hu.2.le⟩)⟩
    exact ((continuousOn_exteriorPhase he) _ (hx ▸ hηExt (by norm_num))).tendsto.comp hext
  have hδ1 := (hδp 1 (by norm_num)).tendsto.mono_left (nhdsWithin_mono (1:ℝ) Ioo_subset_Icc_self)
  have hθ1 := (hθp 1 (by norm_num)).tendsto.mono_left (nhdsWithin_mono (1:ℝ) Ioo_subset_Icc_self)
  have hLim := (hC.sub (hδ1.const_mul 2)).add hθ1
  have hLim' : Tendsto (β∘γ) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝
      (exteriorPhase e s ((x:ℂ)-z)-2*δp 1+θp 1)) := by
    refine hLim.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s:=Ioo (0:ℝ) 1) (a:=1)] with u hu
    change _=β (γ u)
    rw [hβ (hγH u hu)]
    beta_reduce
    have e1 : δp u=δ (γ u):=hδEq hu
    have e2 : θp u=θ (γ u):=hθEq hu
    rw [←e1,←e2]
    have hh := congrArg value (hPathF u (Ioo_subset_Icc_self hu))
    rw [hγfin u (Ioo_subset_Icc_self hu)] at hh
    have heq : tubeFinitePhys T (γ u)=η u:=by
      change localCoord (T.F∘ψ 1) (γ u)-z=η u
      rw [show localCoord (T.F∘ψ 1) (γ u)=η u+z from hh,add_sub_cancel_right]
    rw [heq]
  haveI : NeBot (𝓝[Ioo (0:ℝ) 1] 1):=mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo (show (0:ℝ)≠1 by norm_num)];norm_num)
  exact hRead.trans (tendsto_nhds_unique hLim' (hβ₁.comp hγL₁))

end IGBlueprint.Lib.N25_6
