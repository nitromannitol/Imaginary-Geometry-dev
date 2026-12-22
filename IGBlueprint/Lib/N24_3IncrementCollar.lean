import IGBlueprint.Lib.N24_3TransitionCollar
import IGBlueprint.Lib.N24_3GeneratorBoundary

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N74_1Collar

/-- The mapping-out transition of nested physical hulls has a
holomorphic reflection at every free circle arc. The boundary
limit is read from the actual extended physical inverse maps. -/
theorem nested_chart_free_collar {A B : Region} {f g : SphereMap}
    (hf : Extended f disc A) (hg : Extended g disc B) (hBA : B⊆A)
    {θ δ : ℝ} (hδ : 0<δ) {T : ℂ→ℂ}
    (hTd : DifferentiableOn ℂ T (D∩ball (cis θ) (2*δ)))
    (hTD : MapsTo T (D∩ball (cis θ) (2*δ)) D)
    (hEq : ∀ z∈D∩ball (cis θ) (2*δ),g (pt (T z))=f (pt z))
    (hT0 : ∀ z∈D∩ball (cis θ) (2*δ),T z≠0) :
    ∃ Ψ : ℂ→ℂ,DifferentiableOn ℂ Ψ (ball (cis θ) δ) ∧
      InjOn Ψ (ball (cis θ) δ) ∧ EqOn Ψ T (D∩ball (cis θ) δ) ∧
      ∀ z∈ball (cis θ) δ,(‖z‖<1→‖Ψ z‖<1) ∧
        (‖z‖=1→‖Ψ z‖=1) ∧ (1<‖z‖→1<‖Ψ z‖) := by
  have hV (r : ℝ) : V θ θ r=ball (cis θ) r := by
    ext z
    simp [V]
  have hi : InjOn T (D∩ball (cis θ) (2*δ)) := by
    intro z hz w hw he
    have he' := (hEq z hz).symm.trans ((congrArg (g∘pt) he).trans (hEq w hw))
    exact OnePoint.coe_injective (hf.1.2.2.1.injOn
      (mem_image_of_mem pt hz.1) (mem_image_of_mem pt hw.1) he')
  have hfcl : ContinuousOn (fun z : ℂ=>f (pt z)) (closedBall 0 1) := by
    refine hf.2.comp OnePoint.continuous_coe.continuousOn ?_
    intro z hz
    rw [N20_0.closure_disc_eq_image,show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball (0:ℂ) one_ne_zero]
    exact mem_image_of_mem pt hz
  have hgcl : ContinuousOn (fun z : ℂ=>g (pt z)) (closedBall 0 1) := by
    refine hg.2.comp OnePoint.continuous_coe.continuousOn ?_
    intro z hz
    rw [N20_0.closure_disc_eq_image,show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball (0:ℂ) one_ne_zero]
    exact mem_image_of_mem pt hz
  have hlim (z : ℂ) (hz : ‖z‖=1) (hzB : z∈ball (cis θ) (2*δ)) :
      ∃ L,‖L‖=1 ∧ Tendsto T (𝓝[D] z) (𝓝 L) := by
    let U := D∩ball (cis θ) (2*δ)
    have hfront : f (pt z)∈frontier A :=
      ArcNonconstancy.mapsTo_frontier hf ⟨z,mem_sphere_zero_iff_norm.2 hz,rfl⟩
    have hb (q : ℂ) (hq : q∈D) : g (pt q)≠f (pt z) := by
      intro he
      have hmem := hBA (hg.1.2.2.1.mapsTo (mem_image_of_mem pt hq))
      rw [he] at hmem
      rw [hf.1.2.1.1.frontier_eq] at hfront
      exact hfront.2 hmem
    have hnc (a b : ℝ) (hab : a< b) : ∃ β∈Ioo a b,g (pt (cis β))≠f (pt z) := by
      by_contra! h
      exact ArcNonconstancy.not_const_on_arc hg hab (f (pt z)) h
    have hzcl : z∈closure D := by
      (change _∈closure (Metric.ball (0:ℂ) 1); rw [closure_ball (0:ℂ) one_ne_zero])
      exact mem_closedBall_zero_iff.2 hz.le
    have hzU : z∈closure U := by
      have he := (isOpen_ball : IsOpen (ball (cis θ) (2*δ))).inter_closure (t:=D) ⟨hzB,hzcl⟩
      simpa only [U,inter_comm] using he
    have hUeq : 𝓝[U] z=𝓝[D] z :=
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hzB))
    have hP : Tendsto (fun u : ℂ=>f (pt u)) (𝓝[U] z) (𝓝 (f (pt z))) :=
      ((hfcl z (mem_closedBall_zero_iff.2 hz.le)).mono
        (inter_subset_left.trans ball_subset_closedBall)).tendsto
    obtain ⟨L,hL,_,hTL⟩ := N74_1Refl.tendsto_of_fiber hgcl hnc
      ((convex_ball (0:ℂ) 1).inter (convex_ball (cis θ) (2*δ))) hzU
      hTd.continuousOn hTD hP hEq hb
    exact ⟨L,hL,hUeq ▸ hTL⟩
  have hres := collar_with_norm (α:=θ) (β:=θ) hδ
    (by simp only [hV] at hTd ⊢; exact hTd) (by simp only [hV] at hTD ⊢; exact hTD)
    (by rw [hV];exact hi) (by rw [hV];exact hT0)
    (by rw [hV];exact hlim)
  simp only [hV] at hres ⊢
  exact hres

end IGBlueprint.Lib.N24_3
