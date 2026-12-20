import IGBlueprint.Lib.N37_3Span

/-! A collar around the inverse impression of each point of the closed root interval. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Cy

open IGBlueprint IGBlueprint.RootData IGBlueprint.Lib.N37_3Kl
open IGBlueprint.Lib.N37_3Ed IGBlueprint.Lib.N37_3Gm
open QuantumZipper (fwdMapInv fwdHull H)

open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N37_3 in
theorem cap_near_impression {A : Cap} (hA : A.valid) {x : ℂ}
    (hcl : pt x ∈ closure (onSphere A.inside)) (hxE : pt x ∉ A.edge.trace) :
    ∃ ε > 0, ∀ w ∈ ball x ε, w ∈ H → w ∈ points A.inside := by
  obtain ⟨z₀, hz₀, hU⟩ := hA.2.2.2.2.2.1
  set E := A.edge.trace
  have hEc : IsClosed E := (isCompact_trace _).isClosed
  have hO : IsOpen (((↑) : ℂ → Sph) ⁻¹' Eᶜ) := hEc.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO x hxE
  refine ⟨ε, hε, fun w hw hwH => ?_⟩
  set B := Metric.ball x ε ∩ QuantumZipper.H with hB
  -- a point of the cap in the ball
  have hVo : IsOpen (pt '' Metric.ball x ε) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  obtain ⟨q, hqV, hqU⟩ := mem_closure_iff.1 hcl _ hVo ⟨x, Metric.mem_ball_self hε, rfl⟩
  obtain ⟨z₁, hz₁b, rfl⟩ := hqV
  have hz₁H : z₁ ∈ QuantumZipper.H := by
    obtain ⟨z₂, hz₂, hz₂e⟩ := id hqU
    have : z₂ = z₁ := OnePoint.coe_injective hz₂e
    subst this
    exact inside_le_hWin hA hz₂
  -- the half ball lies in the cap
  have hBpre : IsPreconnected (pt '' B) :=
    ((Convex.inter (convex_ball _ _) (convex_halfSpace_im_gt 0)).isPreconnected).image _
      OnePoint.continuous_coe.continuousOn
  have hBsub : pt '' B ⊆ half \ E := by
    rintro _ ⟨z, ⟨hzb, hzH⟩, rfl⟩
    exact ⟨⟨z, hzH, rfl⟩, hball hzb⟩
  have hBin : pt '' B ⊆ onSphere A.inside := by
    rw [hU]
    have hq : pt z₁ ∈ connectedComponentIn (half \ E) z₀ := by rw [← hU]; exact hqU
    rw [connectedComponentIn_eq hq]
    exact hBpre.subset_connectedComponentIn ⟨z₁, ⟨hz₁b, hz₁H⟩, rfl⟩ hBsub
  obtain ⟨y, hy, he⟩ := hBin ⟨w, ⟨hw, hwH⟩, rfl⟩
  rwa [← OnePoint.coe_injective he]

theorem inverse_collar {d : RootData} {N : Nest} (hN : N.valid)
    (hNI : N.outer.flat ⊆ d.I) {b : Stage} (hc : AllCont b) (hb : d.trace b)
    {s : ℝ≥0} (hse : s < exit b N.inner) (hs : (s : ℝ≥0∞) < b.life)
    {x : ℝ} (hx : x ∈ span (stopped b s) s) :
    ∃ δ > 0, ∀ z ∈ H, ‖z - x‖ < δ →
      (chartS (stopped b s)).2.1 z ∈ points N.middle.inside := by
  let W := b.toDrive.realDriver
  have hW : Continuous W := hc.1.1.comp continuous_real_toNNReal
  have hb0 := hb.2.2.1
  have hW0 : W 0 = 0 := by simp [W, Drive.realDriver, hb0]
  obtain ⟨u, hsu, hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
  have hlt : s < u := ENNReal.coe_lt_coe.1 hsu
  have hgen := (hb.2.2.2.2.1 u hu).1
  have hprefix (r : ℝ) (hr : r ≤ (u : ℝ)) :
      (stopped b u).toDrive.realDriver r = W r :=
    congrArg b.W (min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr))
  have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hgen.1
    (T := u) (by rw [stopped_life]) (U := W) (fun r _ hr => (hprefix r hr.le).symm)
  have hbd := hη.hasBdryLimits hW hW0 s.2 (show (s : ℝ) < u by exact_mod_cast hlt)
  have hK : ∀ z ∈ fwdHull W s, pt z ∈ closure (onSphere N.inner.inside) := by
    have e := N37_3Rs.fwdHull_eq_local (V := (stopped b u).toDrive.realDriver)
      hW s.2 (show (s : ℝ) < u by exact_mod_cast hlt) (fun r hr => hprefix r hr.2)
    erw [← e]
    refine N37_3Cr.hull_subset_closure_cap hN.1 hgen (by rwa [stopped_life]) ?_
    intro r hr
    have hno := (exit_spec hb hc.2 hN.1 (inner_flat_subset hN hNI)).2.2 r (hr.trans_lt hse)
    simpa only [stopped, Function.comp_apply, min_eq_right (hr.trans hlt.le)] using hno
  rw [span_base hb hc.1.1 hs] at hx
  have hy := inverse_in_closed_cap hW hW0 s.2 hbd hN.1 hK hx
  have hwithin := hN.2.2.2.1
  obtain ⟨ε, hε, hball⟩ := cap_near_impression hN.2.1 (closure_mono hwithin.2.2.1 hy)
    (fun h => Set.disjoint_left.1 hwithin.2.2.2 hy h)
  have hxbar : (x : ℂ) ∈ QuantumZipper.Hbar := show 0 ≤ (x : ℂ).im by simp
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    ((hbd.tendsto hxbar) (ball_mem_nhds _ hε))
  have hst := allCont_stopped hc s
  have hs0 : (stopped b s).W 0 = 0 := by simp [hb0]
  have he : chartS (stopped b s) = N37_3.lchart W s := by
    rw [chartS, N37_3Hc.clean_of hst.1 hs0, N37_3K0.lifeT_stopped, lchart_stopped hc.1.1]
  refine ⟨δ, hδ, fun z hz hdist => ?_⟩
  rw [he]
  exact hball (fwdMapInv W s z) (hsub ⟨by rwa [mem_ball, dist_eq_norm], hz⟩)
    (QuantumZipper.RS.fwdMapInv_mem_H hW hW0 s.2 hz)

end IGBlueprint.Lib.N37_3Cy
