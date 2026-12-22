import IGBlueprint.Lib.N5_4ChartCollar
import IGBlueprint.Lib.N25_6FiniteTubeGeometry
import IGBlueprint.Lib.N25_6TerminalPhaseMatch

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper N21_3 N5_4

/-- The two normalizations of an actual tube, at the launch of the pole
chart and at the launch of its finite chart, give exactly the same
absolute branch after the ordinary Möbius derivative correction. -/
theorem tube_calibrations {e : PlaneRay} {s k : ℝ} {z : ℂ} {x : ℝ}
    (hk : flowing k) (he : reciprocalDisk (e.trace s) s (e.inv s))
    (hX : e.X s∈Ioo 0 fullTurn) (T : TerminalTube e s z x)
    (hf : DifferentiableOn ℂ (tubeFinitePhys T) H)
    (hfm : MapsTo (tubeFinitePhys T) H (e.exterior s))
    (hgd : DifferentiableOn ℂ (tubeFiniteDisk T) H)
    (hgi : InjOn (tubeFiniteDisk T) H)
    (hgm : MapsTo (tubeFiniteDisk T) H puncDisc)
    (hgc : ContinuousOn (tubeFiniteDisk T) Hbar)
    (hge : EqOn (tubeFiniteDisk T) (e.jCoord s∘tubeFinitePhys T) H)
    (hg0 : tubeFiniteDisk T 0=cis (-e.U s))
    (hRound : ∀ᶠ t:ℝ in 𝓝 (0:ℝ),‖tubeFiniteDisk T (t:ℂ)‖=1) :
    ∃ α β δ θ : ℂ→ℝ,
      Lift H (localCoord T.F) α∧
      (∃ r>0,∀ side:Side,∀ u∈side.ray,|u|<r→
        Tendsto (fun w=>e.mean (Seed.flow k 0 0) s (localCoord T.F w-z)-chi k*α w)
          (𝓝[H] (u:ℂ)) (𝓝 (side.sign*lam k)))∧
      Lift H (tubeFinitePhys T) β∧
      EqOn β (fun v=>α (poleReceive v)+poleReceiveLift v) H∧
      ContinuousOn δ H∧(∀ v∈H,ArgOf (δ v) (tubeFiniteDisk T v))∧
      Lift H (tubeFiniteDisk T) θ∧
      EqOn β (fun v=>exteriorPhase e s (tubeFinitePhys T v)-2*δ v+θ v) H∧
      Tendsto δ (𝓝[H] (0:ℂ)) (𝓝 (-(e.U s)))∧
      Tendsto θ (𝓝[H] (0:ℂ)) (𝓝 (-(e.U s)+π/2))∧
      ∃ r>0,∀ side:Side,∀ u∈side.ray,|u|<r→
        Tendsto (fun v=>e.mean (Seed.flow k 0 0) s (tubeFinitePhys T v)-chi k*β v)
          (𝓝[H] (u:ℂ)) (𝓝 (side.sign*lam k)) := by
  let P:=localCoord T.F
  let g₀:=localCoord T.G
  have hgmap : MapsTo g₀ H puncDisc:=T.conformal.2.mapsTo.mono_right T.punctured
  have hP : DifferentiableOn ℂ P H:=
    (((isConformalBijection_chart he).1.comp T.conformal.1 hgmap).add_const z).congr T.physicalCoord
  have hPm : MapsTo (fun w=>P w-z) H (e.exterior s) := by
    intro w hw
    change localCoord T.F w-z∈e.exterior s
    rw [T.physicalCoord w hw,add_sub_cancel_right]
    exact (isConformalBijection_chart he).2.mapsTo (hgmap hw)
  have hgEq : EqOn g₀ (fun w=>e.jCoord s (P w-z)) H := by
    intro w hw
    change g₀ w=e.jCoord s (localCoord T.F w-z)
    rw [T.physicalCoord w hw,add_sub_cancel_right,jCoord_chart he (hgmap hw)]
  obtain ⟨hGcoord,hGcont,hGinj⟩:=N5_4.coord_on_closed_half T.continuous T.injective T.closureImage
  have hg₀ : g₀ 0=cis (-e.U s):=congrArg value T.launch
  obtain ⟨α,δ₀,θ₀,hα,hδ₀,hδa₀,hθ₀,hαE,hδL₀,hθL₀,r,hR,hOld⟩:=
    terminal_launch_calibration hk he hX hP hPm hgEq hGcont T.conformal.1 T.conformal.2.injOn hgmap hg₀ T.roundBank
  obtain ⟨β,δ,θ,hβ,hδ,hδa,hθ,hβE,hδL,hθL,r',hr',hFinite⟩:=
    terminal_launch_calibration (z:=0) hk he hX hf
      (by simpa using hfm) (by simpa [Function.comp_def] using hge)
      hgc hgd hgi hgm hg0 hRound
  have hβE' : EqOn β (fun v=>exteriorPhase e s (tubeFinitePhys T v)-2*δ v+θ v) H:=by
    simpa using hβE
  have hGfinite (v:ℂ) (hv:v∈H) : tubeFiniteDisk T v=g₀ (poleReceive v):=by
    change value (T.G (ψ 1 (pt v)))=_
    rw [pole_mobius_pt hv]
    rfl
  have hFfinite (v:ℂ) (hv:v∈H) : tubeFinitePhys T v=P (poleReceive v)-z:=by
    change value (T.F (ψ 1 (pt v)))-z=_
    rw [pole_mobius_pt hv];rfl
  obtain ⟨hpH,_,hpd,hpLift⟩:=poleReceive_spec
  have hp0 : Tendsto poleReceive (𝓝[H] (0:ℂ)) (𝓝[H] (0:ℂ)) := by
    have hpC : ContinuousAt poleReceive (0:ℂ):=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,(eventually_mem_nhdsWithin (s:=H) (a:=(0:ℂ))).mono hpH⟩
    simpa [poleReceive] using hpC.tendsto.mono_left nhdsWithin_le_nhds
  have hpl0 : Tendsto poleReceiveLift (𝓝[H] (0:ℂ)) (𝓝 0) := by
    have harg : ContinuousAt Complex.arg (1:ℂ):=
      Complex.continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (by simp)))
    have hsub : ContinuousAt (fun w:ℂ=>1-w) 0:=continuousAt_const.sub continuousAt_id
    have h := (ContinuousAt.comp (g:=Complex.arg) (f:=fun w:ℂ=>1-w) (x:=(0:ℂ)) (by simpa using harg) hsub).const_mul (-2)
    have h2:=h.tendsto.mono_left (nhdsWithin_le_nhds (s:=H))
    unfold poleReceiveLift
    simpa [Function.comp_def,Complex.arg_one] using h2
  have h0cl : (0:ℂ)∈closure H:=by
    change (0:ℂ)∈closure QuantumZipper.H
    rw [InteractingSLE.closure_H]
    simp [Hbar]
  have hδEq : EqOn δ (δ₀∘poleReceive) H := by
    apply arg_lifts_eq_at_boundary (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected h0cl hδ
      (hδ₀.comp hpd.continuousOn hpH) hδa _
      hδL (hδL₀.comp hp0)
    intro v hv
    rw [hGfinite v hv]
    exact hδa₀ _ (hpH hv)
  have hθEq : EqOn θ (fun v=>θ₀ (poleReceive v)+poleReceiveLift v) H := by
    apply arg_lifts_eq_at_boundary (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected h0cl hθ.1
      ((hθ₀.1.comp hpd.continuousOn hpH).add hpLift.1) hθ.2 _
      hθL (by
        have h:=(hθL₀.comp hp0).add hpl0
        rw [add_zero] at h
        exact h)
    intro v hv
    have hEq := eventuallyEq_of_mem (isOpen_H.mem_nhds hv) (show EqOn (tubeFiniteDisk T) (g₀∘poleReceive) H from hGfinite)
    rw [hEq.deriv_eq,((T.conformal.1.differentiableAt (isOpen_H.mem_nhds (hpH hv))).hasDerivAt.comp v
      (hpd.differentiableAt (isOpen_H.mem_nhds hv)).hasDerivAt).deriv]
    exact N4_5X.argOf_mul (hθ₀.2 _ (hpH hv)) (hpLift.2 _ hv)
  have hβEq : EqOn β (fun v=>α (poleReceive v)+poleReceiveLift v) H := by
    intro v hv
    rw [hβE' hv]
    dsimp only
    rw [hαE (hpH hv),hδEq hv,hθEq hv,hFfinite v hv]
    simp only [Function.comp_apply]
    ring
  exact ⟨α,β,δ,θ,hα,⟨r,hR,hOld⟩,hβ,hβEq,hδ,hδa,hθ,hβE',hδL,hθL,r',hr',by simpa using hFinite⟩

end IGBlueprint.Lib.N25_6
