import IGBlueprint.Lib.N74_1Collar
import IGBlueprint.Lib.N24_3Ambient
import IGBlueprint.Lib.N74_1CollarBase
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N20_0Sphere

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N74_1Collar

/-- For extended disk uniformizations of corresponding complementary
components, a transition given by the ambient homeomorphism has an
actual unique boundary access. This uses nonconstancy of boundary
arcs, so multiple visits of a trace are permitted. -/
theorem transition_circle_limit {A B : Region} {f g : SphereMap}
    (hf : Extended f disc A) (hg : Extended g disc B)
    (H : Sph ≃ₜ Sph) (hAB : H '' A=B)
    {T : ℂ→ℂ} (hT : ContinuousOn T D) (hTD : MapsTo T D D)
    (hEq : ∀ z∈D, g (pt (T z))=H (f (pt z))) {z₀ : ℂ} (hz₀ : ‖z₀‖=1) :
    ∃ L, ‖L‖=1 ∧ g (pt L)=H (f (pt z₀)) ∧ Tendsto T (𝓝[D] z₀) (𝓝 L) := by
  have hfcl : ContinuousOn (fun z : ℂ=>f (pt z)) (closedBall 0 1) := by
    refine hf.2.comp OnePoint.continuous_coe.continuousOn ?_
    intro z hz
    rw [N20_0.closure_disc_eq_image,show D=ball (0:ℂ) 1 from rfl,closure_ball (0:ℂ) one_ne_zero]
    exact mem_image_of_mem pt hz
  have hgcl : ContinuousOn (fun z : ℂ=>g (pt z)) (closedBall 0 1) := by
    refine hg.2.comp OnePoint.continuous_coe.continuousOn ?_
    intro z hz
    rw [N20_0.closure_disc_eq_image,show D=ball (0:ℂ) 1 from rfl,closure_ball (0:ℂ) one_ne_zero]
    exact mem_image_of_mem pt hz
  have hfront : f (pt z₀)∈frontier A :=
    ArcNonconstancy.mapsTo_frontier hf ⟨z₀,mem_sphere_zero_iff_norm.2 hz₀,rfl⟩
  have hfront' : H (f (pt z₀))∈frontier B := by
    rw [←hAB,←H.image_frontier]
    exact mem_image_of_mem H hfront
  have hb (q : ℂ) (hq : q∈D) : g (pt q)≠H (f (pt z₀)) := by
    intro he
    have hmem := hg.1.2.2.1.mapsTo (mem_image_of_mem pt hq)
    rw [he] at hmem
    rw [hg.1.2.1.1.frontier_eq] at hfront'
    exact hfront'.2 hmem
  have hnc (a a' : ℝ) (haa : a<a') :
      ∃ β∈Ioo a a',g (pt (cis β))≠H (f (pt z₀)) := by
    by_contra! h
    apply ArcNonconstancy.not_const_on_arc hg haa (H (f (pt z₀)))
    exact h
  have hzcl : z₀∈closure D := by
    rw [show D=ball (0:ℂ) 1 from rfl,closure_ball (0:ℂ) one_ne_zero]
    exact mem_closedBall_zero_iff.2 hz₀.le
  have hP := ((H.continuous.comp_continuousOn hfcl) z₀ (mem_closedBall_zero_iff.2 hz₀.le)).mono ball_subset_closedBall
  exact N74_1Refl.tendsto_of_fiber hgcl hnc (convex_ball (0:ℂ) 1) hzcl hT hTD hP hEq hb

/-- The actual continuous coordinate transition over a free circle
collar has a univalent holomorphic reflection. The radial access
limit comes from the extended charts, independently of simplicity. -/
theorem transition_reflected_collar {A B : Region} {f g : SphereMap}
    (hf : Extended f disc A) (hg : Extended g disc B)
    (H : Sph ≃ₜ Sph) (hAB : H '' A=B)
    {T : ℂ→ℂ} (hT : ContinuousOn T D) (hTD : MapsTo T D D)
    (hEq : ∀ z∈D,g (pt (T z))=H (f (pt z)))
    {α β δ : ℝ} (hδ : 0<δ)
    (hd : DifferentiableOn ℂ T (D∩V α β (2*δ)))
    (hT0 : ∀ z∈D∩V α β (2*δ),T z≠0) :
    ∃ Ψ : ℂ→ℂ,DifferentiableOn ℂ Ψ (V α β δ) ∧ InjOn Ψ (V α β δ) ∧
      EqOn Ψ T (D∩V α β δ) ∧
      ∀ z∈V α β δ,(‖z‖<1→‖Ψ z‖<1) ∧ (‖z‖=1→‖Ψ z‖=1) ∧
        (1<‖z‖→1<‖Ψ z‖) := by
  have hi : InjOn T D := by
    intro z hz w hw he
    have h := (hEq z hz).symm.trans ((congrArg (g ∘ pt) he).trans (hEq w hw))
    exact OnePoint.coe_injective (hf.1.2.2.1.injOn
      (mem_image_of_mem pt hz) (mem_image_of_mem pt hw) (H.injective h))
  refine collar_with_norm hδ hd (hTD.mono_left inter_subset_left)
    (hi.mono inter_subset_left) hT0 ?_
  intro z hz _
  obtain ⟨L,hL,_,hlim⟩ := transition_circle_limit hf hg H hAB hT hTD hEq hz
  exact ⟨L,hL,hlim⟩

end IGBlueprint.Lib.N24_3
