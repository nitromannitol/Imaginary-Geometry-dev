import IGBlueprint.Lib.N24_3ActualLossMean
import IGBlueprint.Lib.N21_3Clopen
import IGBlueprint.Lib.N24_3PocketInside

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 N20_0 SphereTopology InteractingSLE

/-- An enclosing chart interface with a connected spherical
complement contains every filled pocket of the actual compact hull. -/
theorem pockets_inside_interface {K O : Set ℂ}
    (hKO : K⊆O) (hOconn : IsPreconnected (pt '' O)ᶜ) :
    {w : ℂ|pt w∉unboundedComp K}⊆O := by
  have hPole : pole∈(pt '' O)ᶜ := fun ⟨x,_,hx⟩=>OnePoint.coe_ne_infty x hx
  have hsub : (pt '' O)ᶜ⊆(pt '' K)ᶜ := compl_subset_compl.2 (image_mono hKO)
  have hC := hOconn.subset_connectedComponentIn hPole hsub
  intro w hw
  by_contra hn
  exact hw (hC (show pt w∈(pt '' O)ᶜ from fun ⟨x,hx,h⟩=>hn (OnePoint.coe_injective h ▸ hx)))

/-- The actual reciprocal mean is harmonic on its physical
unbounded exterior, independently of any lost-pocket assumption. -/
theorem actual_exterior_mean_harmonic {e : PlaneRay} {s : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) :
    Harmonic (e.exterior s) (e.extMean p s) := by
  have hB := isConformalBijection_chart he
  have hE : IsOpen (e.exterior s) := he.1.1.2.1.1.preimage OnePoint.continuous_coe
  let I := Function.invFunOn (chart (e.inv s)) (puncDisc:Set ℂ)
  have hI := isConformalBijection_invFunOn isOpen_puncDisc hB
  intro w hw
  have hIw : I w∈(puncDisc:Set ℂ) := hI.2.mapsTo hw
  have hm := N4_1.harmonicAt_comp (harmonicOnNhd_meanDisc he p (I w) hIw.1)
    (hI.1.analyticAt (hE.mem_nhds hw))
  apply (InnerProductSpace.harmonicAt_congr_nhds ?_).1 hm
  filter_upwards [hE.mem_nhds hw] with z hz
  rw [Function.comp_apply,meanDisc_eq he p (hI.2.mapsTo hz),hB.2.surjOn.rightInvOn_invFunOn hz]

/-- Actual pocket-bank comparison and harmonicity of every target
complementary component. The physical bounded pockets are carried
by the chart and retain the inherited regular bank field. -/
theorem actual_transported_banks {e y : PlaneRay} {T : ℝ} {σ : ℝ≃oℝ}
    (he : e.geometricTo T) (hy : y.geometricTo (σ T))
    (hec : e∈planeCont) (hyc : y∈planeCont)
    {c : InteriorChart} (hc : c.good) (W : ℂ≃ₜℂ) (hW0 : W 0=0)
    {O : Set ℂ} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOconn : IsPreconnected (pt '' O)ᶜ) (hOU : O⊆points c.U) (hWF : EqOn W c.f O)
    (hKO : ∀ s≤T,e.trace s⊆O) (htrace : ∀ s≤T,W '' e.trace s=y.trace (σ s))
    {A C : ℝ→ℂ→ℂ} (hAC : PhysicalChartHistory e y T σ W c O A C)
    (hMarks : ∀ s≤T,(y.U (σ s),y.X (σ s))=
      imageMark (fun x=>x+closedArgument
        (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis x)) (e.U s) (e.X s))
    {k : ℝ} (hk : 0< k) (hsB : e.hasBanks (Seed.flow k 0 0) T) :
    y.hasBanks (Seed.flow k 0 0) (σ T) ∧
      ∀ w∈y.outside (σ T)\y.exterior (σ T),
        y.mean (Seed.flow k 0 0) (σ T) w=
          e.mean (Seed.flow k 0 0) T (c.g w)-chi k*c.a w := by
  let p := Seed.flow k 0 0
  have hRec := ((hy.2.2.2 (σ T) le_rfl).2.1).1
  have hExt : IsOpen (y.exterior (σ T)) := hRec.1.1.2.1.1.preimage OnePoint.continuous_coe
  have hK := compact_trace_of_continuous_prefix hy.1 hy.2.2.1 (show σ T≤σ T from le_rfl)
  have hPocket : IsOpen (y.outside (σ T)\y.exterior (σ T)) :=
    isOpen_compl_diff_planePart hK.isClosed hRec.1.1.2.1.1
  have hExterior := unboundedComp_chart_image (K:=e.trace T) (W:=W) (f:=W) (fun _ _=>rfl)
  rw [htrace T le_rfl] at hExterior
  have hSource (w : ℂ) (hw : w∈y.outside (σ T)\y.exterior (σ T)) :
      W.symm w∈e.outside T\e.exterior T := by
    refine ⟨?_,?_⟩
    · intro hh
      exact hw.1 ((htrace T le_rfl) ▸ ⟨W.symm w,hh,W.apply_symm_apply w⟩)
    · intro hh
      apply hw.2
      change pt w∈unboundedComp (y.trace (σ T))
      rw [←hExterior]
      refine ⟨pt (W.symm w),hh,?_⟩
      change pt (W (W.symm w))=pt w
      rw [W.apply_symm_apply]
  have hPoint (w : ℂ) (hw : w∈y.outside (σ T)\y.exterior (σ T)) : W.symm w∈O :=
    pockets_inside_interface (hKO T le_rfl) hOconn (hSource w hw).2
  have hW (w : ℂ) (hw : w∈y.outside (σ T)\y.exterior (σ T)) : c.g w=W.symm w := by
    have hh := hWF (hPoint w hw)
    rw [W.apply_symm_apply] at hh
    have hg : c.g (c.f (W.symm w))=W.symm w := hc.2.2.2.2.2.1.1 (hOU (hPoint w hw))
    rwa [←hh] at hg
  have hV (w : ℂ) (hw : w∈y.outside (σ T)\y.exterior (σ T)) : w∈points c.V := by
    rw [←W.apply_symm_apply w,hWF (hPoint w hw)]
    exact (chart_bijections hc).1.2.mapsTo (hOU (hPoint w hw))
  have hLoss (w : ℂ) (hw : w∈y.outside (σ T)\y.exterior (σ T)) :
      Tendsto σ.symm (𝓝[<] (y.loss w)) (𝓝[<] (e.loss (c.g w))) ∧
      Tendsto (fun v=>y.extMean p v w-e.extMean p (σ.symm v) (c.g w)+chi k*c.a w)
        (𝓝[<] (y.loss w)) (𝓝 0) := by
    have hw₀ : W.symm w≠0 := fun h=>(hSource w hw).1 (h.symm ▸ zero_mem_trace e T)
    have hclock := (actual_loss_clock he hy W hW0 htrace hw₀ (hSource w hw).2).1
    rw [W.apply_symm_apply] at hclock
    refine ⟨?_,?_⟩
    · rw [hW w hw,hclock]
      have ht : Tendsto σ.symm (𝓝[<] (σ (e.loss (W.symm w))))
          (𝓝[<] (σ.symm (σ (e.loss (W.symm w))))) :=
        (σ.symm.continuous.continuousAt (x:=σ (e.loss (W.symm w)))).continuousWithinAt.tendsto_nhdsWithin
          (fun u hu=>σ.symm.strictMono hu)
      rwa [σ.symm_apply_apply] at ht
    · have h := actual_loss_mean_difference he hy hec hyc hc W hW0 hO hOc hOconn hOU hWF hKO htrace hAC hMarks hk
        hw₀ (hPoint w hw) (hSource w hw).2
      rwa [W.apply_symm_apply,←hW w hw] at h
  have hMapped : MapsTo c.g (y.outside (σ T)\y.exterior (σ T)) (e.outside T\e.exterior T) :=
    fun w hw=>hW w hw ▸ hSource w hw
  refine ⟨banks_of_transported_loss hc hsB hExt (actual_exterior_mean_harmonic hRec p) hPocket hV
    hMapped (fun w hw=>⟨σ.symm,(hLoss w hw).1,(hLoss w hw).2⟩),?_⟩
  intro w hw
  exact (mean_at_transported_loss hsB (hMapped hw) hw (hLoss w hw).1 (hLoss w hw).2).1

end IGBlueprint.Lib.N24_3
