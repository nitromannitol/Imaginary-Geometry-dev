import IGBlueprint.Lib.N24_3TransitionMap

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N74_1Collar SphereTopology

/-- The frontier of the unbounded component of a compact planar
trace is contained in the trace, on the actual sphere. -/
theorem exterior_frontier_subset_trace {K : Set ℂ} (hK : IsCompact K) :
    frontier (unboundedComp K)⊆pt '' K := by
  let A := pt '' K
  have hA : IsClosed A := (hK.image OnePoint.continuous_coe).isClosed
  let C := connectedComponentIn Aᶜ pole
  have ho : IsOpen C := hA.isOpen_compl.connectedComponentIn
  intro q hq
  by_contra hn
  have hn' : q∈Aᶜ := hn
  obtain ⟨U,hU,hUc,hUA⟩ := locallyConnectedSpace_iff_connected_subsets.1
    (inferInstance : LocallyConnectedSpace Sph) q Aᶜ (hA.isOpen_compl.mem_nhds hn')
  obtain ⟨w,hwU,hwC⟩ := mem_closure_iff_nhds.1 hq.1 U hU
  have hsub := hUc.subset_connectedComponentIn hwU hUA
  have he : connectedComponentIn Aᶜ pole=connectedComponentIn Aᶜ w :=
    connectedComponentIn_eq hwC
  have hqC : q∈C := by
    change q∈connectedComponentIn Aᶜ pole
    rw [he]
    exact hsub (mem_of_mem_nhds hU)
  exact hq.2 (ho.interior_eq.symm ▸ hqC)

/-- Any prescribed neighborhood of the trace contains the physical
image of a sufficiently narrow inner collar of the normalized map. -/
theorem reciprocal_collar_clearance {K : Set ℂ} {s : ℝ} {f : SphereMap}
    (hK : IsCompact K) (hf : reciprocalDisk K s f)
    {O : Set ℂ} (ho : IsOpen O) (hKO : K⊆O) :
    ∃ δ>0,δ<1/2 ∧ ∀ α β : ℝ,∀ z∈D∩V α β (2*δ),
      f (pt z)∈pt '' O ∧ z≠0 := by
  have hfc : ContinuousOn (fun z : ℂ=>f (pt z)) (closedBall 0 1) := by
    refine hf.1.2.comp OnePoint.continuous_coe.continuousOn ?_
    intro z hz
    rw [N20_0.closure_disc_eq_image,show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball (0:ℂ) one_ne_zero]
    exact mem_image_of_mem pt hz
  have hOo : IsOpen (pt '' O) := OnePoint.isOpenEmbedding_coe.isOpenMap O ho
  obtain ⟨U,hU,he⟩ := continuousOn_iff'.1 hfc (pt '' O) hOo
  have hcircle : sphere (0:ℂ) 1⊆U := by
    intro z hz
    have hbound : f (pt z)∈pt '' K := exterior_frontier_subset_trace hK
      (ArcNonconstancy.mapsTo_frontier hf.1 ⟨z,hz,rfl⟩)
    have hz' : z∈(fun z : ℂ=>f (pt z)) ⁻¹' (pt '' O)∩closedBall 0 1 :=
      ⟨image_mono hKO hbound,sphere_subset_closedBall hz⟩
    rw [he] at hz'
    exact hz'.1
  obtain ⟨r,hr,hrU⟩ := (isCompact_sphere _ _).exists_thickening_subset_open hU hcircle
  let δ := min (r/3) (1/4)
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  have hδr : 2*δ< r := by
    have h := min_le_left (r/3) (1/4)
    dsimp [δ]
    linarith
  have hδ1 : δ≤1/4 := min_le_right _ _
  refine ⟨δ,hδ,by linarith,fun α β z hz=>?_⟩
  obtain ⟨a,ha⟩ := mem_iUnion.1 hz.2
  obtain ⟨_,hza'⟩ := mem_iUnion.1 ha
  have hcis : ‖cis a‖=1 := IGBlueprint.Lib.norm_cis a
  have hdist : dist z (cis a)<2*δ := mem_ball.1 hza'
  have hzU : z∈U := hrU (mem_thickening_iff.2
    ⟨cis a,mem_sphere_zero_iff_norm.2 hcis,hdist.trans hδr⟩)
  have hz' : z∈U∩closedBall 0 1 := ⟨hzU,ball_subset_closedBall hz.1⟩
  rw [←he] at hz'
  refine ⟨hz'.1,?_⟩
  intro h
  rw [h,dist_comm,dist_zero_right,hcis] at hdist
  linarith

/-- The complete fixed-time reciprocal transition for a physical
interior chart extends holomorphically and univalently through a
circle collar. The actual domains and trace sets supply the
clearance, and all circle points have their true boundary access. -/
theorem actual_chart_circle_extension {K L : Set ℂ} {s t : ℝ} {f g : SphereMap}
    (hK : IsCompact K) (hK0 : (0:ℂ)∈K) (hL0 : (0:ℂ)∈L)
    (hf : reciprocalDisk K s f) (hg : reciprocalDisk L t g)
    (W : ℂ ≃ₜ ℂ) (hW : W '' K=L)
    {F : ℂ→ℂ} {O : Set ℂ} (ho : IsOpen O) (hKO : K⊆O)
    (hFO : DifferentiableOn ℂ F O) (hWF : EqOn W F O) :
    ∃ T : ℂ→ℂ,ContinuousOn T D ∧ MapsTo T D D ∧
      (∀ z∈D,g (pt (T z))=W.onePointCongr (f (pt z))) ∧
      ∃ δ>0,∀ α β : ℝ,∃ Ψ : ℂ→ℂ,
        DifferentiableOn ℂ Ψ (V α β δ) ∧ InjOn Ψ (V α β δ) ∧
        EqOn Ψ T (D∩V α β δ) ∧
          ∀ z∈V α β δ,(‖z‖<1→‖Ψ z‖<1) ∧
            (‖z‖=1→‖Ψ z‖=1) ∧ (1<‖z‖→1<‖Ψ z‖) := by
  obtain ⟨T,hT,hTD,hEq,hd,hT0⟩ :=
    actual_reciprocal_transition hK0 hL0 hf hg W hW ho hFO hWF
  obtain ⟨δ,hδ,_,hclr⟩ := reciprocal_collar_clearance hK hf ho hKO
  have hAB : W.onePointCongr '' unboundedComp K=unboundedComp L := by
    rw [←hW]
    exact unboundedComp_chart_image (W:=W) (f:=W) (fun _ _=>rfl)
  refine ⟨T,hT,hTD,hEq,δ,hδ,fun α β=>?_⟩
  have hsub : D∩V α β (2*δ)⊆D\{0} ∩ (localCoord f) ⁻¹' O := by
    intro z hz
    obtain ⟨hfin,hz0⟩ := hclr α β z hz
    obtain ⟨w,hw,he⟩ := hfin
    refine ⟨⟨hz.1,hz0⟩,?_⟩
    change localCoord f z∈O
    rw [Hydro.localCoord_pt he.symm]
    exact hw
  exact transition_reflected_collar hf.1 hg.1 W.onePointCongr hAB hT hTD hEq hδ
    (hd.mono hsub) (fun z hz=>hT0 z (hsub hz).1)

end IGBlueprint.Lib.N24_3
