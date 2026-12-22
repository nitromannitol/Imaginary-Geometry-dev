import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N25_6PhysicalTubeChart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N4_5B

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper N21_3

/-- The two genuine endpoint neighborhoods of a reciprocal Jordan
tube give actual intervals of its uniformization on the old circle
and on the receiving physical real line. -/
theorem reciprocal_tube_bank_intervals {e : PlaneRay} {s a : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {V : Set ℂ}
    (hVD : V⊆puncDisc) (hVH : ∀ u∈V,a<(chart (e.inv s) u).im)
    {p q : ℂ} (hp : ‖p‖=1) (hq : q∈puncDisc)
    {G : SphereMap} (hGc : ContinuousOn G (closure half))
    (hGi : InjOn G (closure half))
    (hGcl : G '' closure half=pt '' closure V)
    (hG : SupercriticalConformalCovariance.IsConformalBijection (localCoord G) H V)
    (hG₀ : G (pt 0)=pt p) (hG₁ : G pole=pt q)
    (hCol₀ : ∃ d>0,ball p d∩ball 0 1⊆V)
    (hCol₁ : ∃ d>0,ball q d∩{w | w∈puncDisc∧a<(chart (e.inv s) w).im}⊆V)
    {z : ℂ} (hz : z.im= -a)
    (hTrace : IsClosed (pt '' e.trace s)) :
    let F := translate z∘e.inv s∘G
    (∀ᶠ u in 𝓝 (0:ℝ),F (realPt u)∈translate z '' (pt '' e.trace s))∧
      (∀ᶠ u in 𝓝 (0:ℝ),∃ v:ℝ,F (exchange (realPt u))=realPt v)∧
    (∀ᶠ u:ℝ in 𝓝 (0:ℝ),‖localCoord G (u:ℂ)‖=1) := by
  intro F
  have hGfin : ∀ y∈closure half,G y≠pole := by
    intro y hy he
    obtain ⟨v,hv,hv'⟩:=hGcl ▸ mem_image_of_mem G hy
    exact pt_ne_pole v (hv'.trans he)
  have hGcoord : ∀ w∈H,pt (localCoord G w)=G (pt w) := fun w hw=>
    N4_5.pt_value' (hGfin _ (subset_closure (N1_1.pt_mem_half_iff.2 hw)))
  have hGoutside : ∀ y∈closure half\half,value (G y)∉V := by
    intro y hy hv
    obtain ⟨w,hw,he⟩:=hG.2.surjOn hv
    have hread : G (pt w)=G y := by
      rw [←hGcoord w hw,he,N4_5.pt_value' (hGfin y hy.1)]
    have hy' := hGi (subset_closure (N1_1.pt_mem_half_iff.2 hw)) hy.1 hread
    exact hy.2 (hy' ▸ N1_1.pt_mem_half_iff.2 hw)
  have hGmem : ∀ y∈closure half,value (G y)∈closure V := by
    intro y hy
    obtain ⟨v,hv,he⟩:=hGcl ▸ mem_image_of_mem G hy
    rw [←he]
    exact hv
  have hVDcl : closure V⊆closedBall (0:ℂ) 1 := by
    rw [←closure_ball (0:ℂ) one_ne_zero]
    exact closure_mono (hVD.trans fun _ hw=>hw.1)
  let g₀ (u:ℝ):=value (G (realPt u))
  let g₁ (u:ℝ):=value (G (exchange (realPt u)))
  have hG₀c : ContinuousAt (fun u:ℝ=>G (realPt u)) 0 := by
    have hc : Continuous (fun u:ℝ=>G (realPt u)) := continuousOn_univ.1
      (hGc.comp (OnePoint.continuous_coe.comp continuous_ofReal).continuousOn
        (fun u _=>N9_8.realPt_mem_closure_half u))
    exact hc.continuousAt
  have hG₁c : ContinuousAt (fun u:ℝ=>G (exchange (realPt u))) 0 := by
    have hc : Continuous (fun u:ℝ=>G (exchange (realPt u))) := continuousOn_univ.1
      (hGc.comp (N17_2Rev.continuous_exchange.comp
        (OnePoint.continuous_coe.comp continuous_ofReal)).continuousOn
        (fun u _=>N17_2Raw.mapsTo_exchange (N9_8.realPt_mem_closure_half u)))
    exact hc.continuousAt
  have hg₀0 : g₀ 0=p := by
    simp [g₀,realPt,hG₀]
    try rfl
  have hg₁0 : g₁ 0=q := by
    simp [g₁,realPt,N7_1C.exchange_zero,hG₁]
    try rfl
  have hg₀c : ContinuousAt g₀ 0 :=
    ContinuousAt.comp (f:=fun u:ℝ=>G (realPt u)) (x:=(0:ℝ))
      (N4_5.continuousAt_value (hGfin _ (N9_8.realPt_mem_closure_half 0))) hG₀c
  have hg₁c : ContinuousAt g₁ 0 :=
    ContinuousAt.comp (f:=fun u:ℝ=>G (exchange (realPt u))) (x:=(0:ℝ))
      (N4_5.continuousAt_value (hGfin _ (N17_2Raw.mapsTo_exchange (N9_8.realPt_mem_closure_half 0)))) hG₁c
  obtain ⟨d₀,hd₀,hsub₀⟩:=hCol₀
  obtain ⟨d₁,hd₁,hsub₁⟩:=hCol₁
  have hcircle : ∀ᶠ u in 𝓝 (0:ℝ),g₀ u∈circle := by
    filter_upwards [hg₀c.eventually (by rw [hg₀0];exact ball_mem_nhds p hd₀)] with u hu
    have hCl:=hVDcl (hGmem _ (N9_8.realPt_mem_closure_half u))
    have hn := hGoutside _ (N4_5B.realPt_mem_frontier u)
    have hN : g₀ u∉ball (0:ℂ) 1:=fun h=>hn (hsub₀ ⟨hu,h⟩)
    exact mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hCl)
      (le_of_not_gt (fun h=>hN (mem_ball_zero_iff.2 h))))
  have hrecv : ∀ᶠ u in 𝓝 (0:ℝ),g₁ u∈puncDisc∧(chart (e.inv s) (g₁ u)).im=a := by
    filter_upwards [hg₁c.eventually (by rw [hg₁0];exact puncDisc.isOpen.mem_nhds hq),
      hg₁c.eventually (by rw [hg₁0];exact ball_mem_nhds q hd₁)] with u hu hu'
    have hcl := N17_2Raw.mapsTo_exchange (N9_8.realPt_mem_closure_half u)
    have hn : exchange (realPt u)∉half := by
      intro he
      have he':=N17_2Raw.mapsTo_exchange_half he
      rw [N3_2.exchange_exchange] at he'
      exact (N4_5B.realPt_mem_frontier u).2 he'
    have hNo:=hGoutside _ ⟨hcl,hn⟩
    have hUpper : (g₁ u)∈{w:ℂ|a≤(chart (e.inv s) w).im} := by
      have hc : ContinuousAt (fun w=>(chart (e.inv s) w).im) (g₁ u):=
        continuous_im.continuousAt.comp
          ((isConformalBijection_chart hf).1.continuousOn.continuousAt (puncDisc.isOpen.mem_nhds hu))
      haveI : (𝓝[V] (g₁ u)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hGmem _ hcl)
      exact isClosed_Ici.mem_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun w hw=> (hVH w hw).le)
    exact ⟨hu,le_antisymm (le_of_not_gt (fun h=>hNo (hsub₁ ⟨hu',hu,h⟩))) hUpper⟩
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hcircle] with u hu
    have he := N4_5.pt_value' (hGfin _ (N9_8.realPt_mem_closure_half u))
    have hfr := ArcNonconstancy.mapsTo_frontier hf.1 (show pt (g₀ u)∈unitCircle from ⟨g₀ u,hu,rfl⟩)
    have htr : e.inv s (pt (g₀ u))∈pt '' e.trace s :=
      SphereTopology.frontier_subset_of_isComp_compl hTrace
        ⟨pole,fun ⟨w,_,h⟩=>pt_ne_pole w h,rfl⟩ hfr
    exact ⟨_,htr,by change translate z (e.inv s (pt (g₀ u)))=translate z (e.inv s (G (realPt u)));rw [he]⟩
  · filter_upwards [hrecv] with u hu
    have he:=N4_5.pt_value' (hGfin _ (N17_2Raw.mapsTo_exchange (N9_8.realPt_mem_closure_half u)))
    have hval : F (exchange (realPt u))=pt (chart (e.inv s) (g₁ u)+z) := by
      change translate z (e.inv s (G (exchange (realPt u))))=_
      rw [←he,chart_spec hf hu.1]
      rfl
    refine ⟨(chart (e.inv s) (g₁ u)+z).re,?_⟩
    rw [hval]
    apply congrArg pt
    exact Complex.ext rfl (by rw [add_im,hu.2,hz,add_neg_cancel];simp)

  · exact hcircle.mono fun u hu=>mem_sphere_zero_iff_norm.1 hu

end IGBlueprint.Lib.N25_6
