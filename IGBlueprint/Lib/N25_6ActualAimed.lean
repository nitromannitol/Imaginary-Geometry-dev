import IGBlueprint.Lib.N25_6ActualTailArc
import IGBlueprint.Lib.N25_6TerminalLaunch
import IGBlueprint.Lib.N25_6TubeInverseAccess
import IGBlueprint.Lib.N25_6FrontTrace
import IGBlueprint.Lib.N29_1B

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper N21_3

/-- Construct the literal data for the approved local-opening Aimed
predicate at every separated fresh cut of a landing tail. The
statement is independent of the S25Interior root import. -/
theorem actual_aimed_data {z : ℂ} (hz : z∈H) {γ : Ray} {s x k : ℝ} (hk : flowing k)
    (hEx : Exhausts (around hWin z) (exhauster (around hWin z)))
    (hC : Ray.consistent (exhauster (around hWin z)) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around hWin z) γ n))
    (hc : ∀ n,γ n∈N20_0.planeCont) (hs : Ray.live (around hWin z) γ s)
    (hInj : InjOn (Ray.atPoint hWin z γ) {u | s≤u∧Ray.live (around hWin z) γ u})
    (hFresh : ∀ u∈{u | s≤u∧Ray.live (around hWin z) γ u},s<u→
      Ray.atPoint hWin z γ u∉(Ray.front hWin z γ s).finiteTrace)
    (hX : (Ray.atClock (around hWin z) γ s).X s∈Ioo 0 fullTurn)
    (hLand : ∀ ε : ℝ,0<ε→∃ i,∀ t,Ray.live (around hWin z) γ t→
      Ray.endTime (around hWin z) γ i<t→sdist (pt (Ray.atPoint hWin z γ t)) (realPt x)<ε) :
    let e:=Ray.atClock (around hWin z) γ s
    let c:=Ray.front hWin z γ s
    ∃ F : SphereMap,∃ α : ℂ→ℝ,
      F '' half⊆half\c.trace∧
      (∀ᶠ u in 𝓝 (0:ℝ),F (realPt u)∈c.trace)∧
      (∀ᶠ u in 𝓝 (0:ℝ),∃ v:ℝ,F (exchange (realPt u))=realPt v)∧
      ChordChart F (F '' half) c.finish (realPt x)∧Lift H (localCoord F) α∧
      (∀ t,s<t→Ray.live (around hWin z) γ t→pt (Ray.atPoint hWin z γ t)∈F '' half)∧
      Tendsto (fun u=>InverseOn F half (pt (Ray.atPoint hWin z γ u))) (𝓝[>] s) (𝓝 (pt 0))∧
      ∃ r>0,∀ side : Side,∀ u∈side.ray,|u|<r→
        Tendsto (fun w=>e.mean (Seed.flow k 0 0) s (localCoord F w-z)-chi k*α w)
          (𝓝[H] (u:ℂ)) (𝓝 (side.sign*lam k)) := by
  intro e c
  have hgeo := atClock_geometric hAd hs
  have hAt := (hgeo.2.2.2 s le_rfl).2.1
  obtain ⟨hK,hFront⟩:=actual_front_clearance hz hEx hC hAd hc hs
  obtain ⟨hTrace,hFinish⟩ := front_trace_finish hAd hs
  obtain ⟨η,hηc,hηi,hη₀,hη₁,hηExt,hηH,hηRead,hLaunch⟩ :=
    actual_fresh_centered_arc hz hEx hC hAd hc hs hInj hFresh hLand
  let p:=cis (e.w s)
  have hp : ‖p‖=1:=(show ∀ a:ℝ,‖cis a‖=1 from fun a=>by unfold cis;exact Complex.norm_exp_ofReal_mul_I _) _
  have hTip : e.inv s (pt p)=pt (η 0) := by rw [hη₀];exact hAt.2
  have hKcl : IsClosed (pt '' e.trace s) := (hK.image OnePoint.continuous_coe).isClosed
  obtain ⟨G,F,V,hFG,hGc,hGi,hGcl,hG,hG₀,hG₁,hV,hVo,hF,hFA,hBank₀,hBank₁,hNorm,hTailChart,hFcoord,_,_⟩ :=
    exists_terminal_tube_chart hAt.1 hFront hKcl hp hηc hηi hηExt hηH hη₁ hTip hLaunch
  let g:=localCoord G
  let P:=localCoord F
  have hPg : EqOn P (fun w=>chart (e.inv s) (g w)+z) H:=hFcoord
  have hFd : DifferentiableOn ℂ P H :=
    (((isConformalBijection_chart hAt.1).1.comp hG.1 (hG.2.mapsTo.mono_right hV)).add_const z).congr hPg
  have hMap : MapsTo (fun w=>P w-z) H (e.exterior s) := by
    intro w hw
    beta_reduce
    rw [hPg hw,add_sub_cancel_right]
    exact (isConformalBijection_chart hAt.1).2.mapsTo (hV (hG.2.mapsTo hw))
  have hgEq : EqOn g (fun w=>e.jCoord s (P w-z)) H := by
    intro w hw
    beta_reduce
    rw [hPg hw,add_sub_cancel_right,jCoord_chart hAt.1 (hV (hG.2.mapsTo hw))]
  have hGfin : ∀ q∈closure half,G q≠pole := by
    intro q hq
    obtain ⟨v,hv,hv'⟩:=hGcl ▸ mem_image_of_mem G hq
    exact fun h=>OnePoint.coe_ne_infty v (hv'.trans h)
  have hgC : ContinuousOn g Hbar := by
    have hm : MapsTo pt Hbar (closure half):=fun w hw=>N1_1.pt_mem_cl hw
    have hh := hGc.comp OnePoint.continuous_coe.continuousOn hm
    exact fun w hw=>(N4_5.continuousAt_value (hGfin _ (hm hw))).tendsto.comp (hh w hw)
  have hg₀ : g 0=cis (-(e.U s)) := by
    change value (G (pt 0))=_
    rw [hG₀]
    change p=_
    unfold p PlaneRay.w
    exact N29_1.cis_neg_fracTurn _
  obtain ⟨α,δ,θ,hα,_,_,_,_,_,_,hCal⟩ := terminal_launch_calibration hk hAt.1 hX hFd hMap hgEq
    hgC hG.1 hG.2.injOn (hG.2.mapsTo.mono_right hV) hg₀ hNorm
  let f:=tailClock (Ray.endTime (around hWin z) γ) s
  have hE : StrictMono (Ray.endTime (around hWin z) γ) :=
    strictMono_nat_of_lt_succ fun n=>(adjacent_strict_record hEx hC hAd n).1
  obtain ⟨hfc,hfm,hf₀,hf⟩:=tailClock_spec hE hs
  have hTail (t:ℝ) (ht:s<t) (hl:Ray.live (around hWin z) γ t) :
      ∃ u∈Ioo (0:ℝ) 1, t=f u ∧ η u+z=Ray.atPoint hWin z γ t := by
    have h := show t∈f '' Ico 0 1 from by rw [hf];exact ⟨ht.le,hl⟩
    obtain ⟨u,hu,rfl⟩:=h
    have hu₀ : 0<u:=lt_of_le_of_ne hu.1 (fun hh=>ht.ne (by rw [←hh];exact hf₀.symm))
    exact ⟨u,⟨hu₀,hu.2⟩,rfl,hηRead u hu⟩
  have hTailOut (t:ℝ) (ht:s<t) (hl:Ray.live (around hWin z) γ t) :
      Ray.atPoint hWin z γ t-z∈e.exterior s := by
    obtain ⟨u,hu,_,huη⟩:=hTail t ht hl
    rw [←huη,add_sub_cancel_right]
    exact hηExt ⟨hu.1,hu.2.le⟩
  have hCover (t:ℝ) (ht:s<t) (hl:Ray.live (around hWin z) γ t) :
      pt (Ray.atPoint hWin z γ t)∈F '' half := by
    obtain ⟨u,hu,_,he⟩:=hTail t ht hl
    rw [←he]
    exact hTailChart u hu
  rw [hη₀,←hFinish] at hF
  rw [←hTrace] at hFA
  have hBank₀' : ∀ᶠ u in 𝓝 (0:ℝ),F (realPt u)∈c.trace := by
    filter_upwards [hBank₀] with u hu
    change F (realPt u)∈(Ray.front hWin z γ s).trace
    rw [hTrace]
    exact hu
  obtain ⟨n,hn⟩:=hs
  let T:=Ray.endTime (around hWin z) γ (n+1)
  have hsT : s<T:=hn.trans_lt (hE (Nat.lt_succ_self n))
  have hT : Ray.live (around hWin z) γ T:=⟨n+1,le_rfl⟩
  have hExt : ∀ u∈Ioo s T,Ray.atPoint hWin z γ u-z∈e.exterior s :=
    fun u hu=>hTailOut u hu.1 ⟨n+1,hu.2.le⟩
  have hLim := actual_reciprocal_launch hEx hC hAd hc hsT hT hExt
  have hRead : ∀ᶠ u in 𝓝[>] s,∃ w∈half,G w=pt (e.jCoord s (Ray.atPoint hWin z γ u-z))∧
      translate z (e.inv s (pt (e.jCoord s (Ray.atPoint hWin z γ u-z))))=pt (Ray.atPoint hWin z γ u) := by
    filter_upwards [Ioo_mem_nhdsGT hsT] with u hu
    have hExtu := hExt u hu
    obtain ⟨w,hw,hFw⟩:=hCover u hu.1 ⟨n+1,hu.2.le⟩
    obtain ⟨v,hv,rfl⟩:=hw
    have hGv : G (pt v)=pt (g v) := (N4_5.pt_value' (hGfin _ (subset_closure (N1_1.pt_mem_half_iff.2 hv)))).symm
    have hFv : F (pt v)=pt (P v) :=
      (N4_5.pt_value' (fun h=>N17_2Comp.pole_not_mem_half (h ▸ (hFA ⟨pt v,N1_1.pt_mem_half_iff.2 hv,rfl⟩).1))).symm
    have hEq : P v=Ray.atPoint hWin z γ u:=OnePoint.coe_injective (hFv.symm.trans hFw)
    refine ⟨pt v,N1_1.pt_mem_half_iff.2 hv,?_,?_⟩
    · rw [hGv,hgEq hv]
      beta_reduce
      rw [hEq]
    · rw [chart_spec hAt.1 (jCoord_mem hAt.1 hExtu),chart_jCoord hAt.1 hExtu]
      change pt (Ray.atPoint hWin z γ u-z+z)=_
      rw [sub_add_cancel]
  have hFself : ChordChart F (F '' half) (F (pt 0)) (F pole) := by
    -- Endpoint equalities are part of the two-ended chord specification.
    rw [hF.2.1,hF.2.2]
    exact hF
  have hInv:=inverse_access_of_reciprocal_read hFself hGc hGi hG₀ hFG hLim hRead
  exact ⟨F,α,hFA,hBank₀',hBank₁,hF,hα,hCover,hInv,hCal⟩

end IGBlueprint.Lib.N25_6
