import IGBlueprint.Lib.N74_1Collar

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N74_1Collar

/-- The image of a reflected collar contains a relative interior neighborhood
of each surviving boundary value, and the actual interior inverse converges
there to the corresponding boundary point. -/
theorem image_and_inverse_nhds_of_collar {G : ℂ → ℂ} {α β δ : ℝ} (hδ : 0 < δ)
    (hGd : DifferentiableOn ℂ G (D ∩ V α β (2*δ)))
    (hGD : MapsTo G (D ∩ V α β (2*δ)) D)
    (hGi : InjOn G D)
    (hG0 : ∀ z ∈ D ∩ V α β (2*δ), G z ≠ 0)
    (hlim : ∀ z, ‖z‖ = 1 → z ∈ V α β (2*δ) → ∃ L, ‖L‖ = 1 ∧ Tendsto G (𝓝[D] z) (𝓝 L))
    {z L : ℂ} (hz : ‖z‖ = 1) (hzV : z ∈ V α β δ)
    (hGL : Tendsto G (𝓝[D] z) (𝓝 L)) :
    G '' D ∈ 𝓝[D] L ∧ Tendsto (Function.invFunOn G D) (𝓝[D] L) (𝓝 z) := by
  obtain ⟨Ψ,hΨd,hΨi,hΨG,hΨval⟩ := collar_with_norm hδ hGd hGD
    (hGi.mono inter_subset_left) hG0 hlim
  have hO := isOpen_V α β δ
  have hcl : z ∈ closure D := by
    rw [show D = ball (0 : ℂ) 1 from rfl,closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.2 hz.le
  haveI : (𝓝[D] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hΨlim : Tendsto Ψ (𝓝[D] z) (𝓝 (Ψ z)) :=
    (hΨd.continuousOn.continuousAt (hO.mem_nhds hzV)).tendsto.mono_left nhdsWithin_le_nhds
  have hEq : Ψ =ᶠ[𝓝[D] z] G := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzV)]
      with w hw hwV
    exact hΨG ⟨hw,hwV⟩
  have hΨz : Ψ z = L := tendsto_nhds_unique hΨlim (hGL.congr' hEq.symm)
  have hInner (w : ℂ) (hw : w ∈ V α β δ) (h : Ψ w ∈ D) : w ∈ D := by
    have hh := mem_ball_zero_iff.1 h
    apply mem_ball_zero_iff.2
    rcases lt_trichotomy ‖w‖ 1 with h1|h1|h1
    · exact h1
    · rw [(hΨval w hw).2.1 h1] at hh
      exact (lt_irrefl _ hh).elim
    · exact (not_lt_of_ge ((hΨval w hw).2.2 h1).le hh).elim
  have hlocal {W : Set ℂ} (hW : IsOpen W) (hzW : z ∈ W) (hWV : W ⊆ V α β δ) :
      G '' (D ∩ W) ∈ 𝓝[D] L := by
    have hIm := QuantumZipper.CA.isOpen_image_of_injOn hO hΨd hΨi hW hWV
    have hL : L ∈ Ψ '' W := ⟨z,hzW,hΨz⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hIm.mem_nhds hL),self_mem_nhdsWithin] with w hw hwD
    obtain ⟨u,hu,rfl⟩ := hw
    have huD := hInner u (hWV hu) hwD
    exact ⟨u,⟨huD,hu⟩,(hΨG ⟨huD,hWV hu⟩).symm⟩
  refine ⟨mem_of_superset (hlocal hO hzV subset_rfl) (image_mono inter_subset_left),?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let W := ball z ε ∩ V α β δ
  have hW : IsOpen W := isOpen_ball.inter hO
  have hzW : z ∈ W := ⟨mem_ball_self hε,hzV⟩
  filter_upwards [hlocal hW hzW inter_subset_right] with w hw
  obtain ⟨u,hu,rfl⟩ := hw
  rw [hGi.leftInvOn_invFunOn hu.1]
  exact mem_ball.1 hu.2.1

end IGBlueprint.Lib.N29_1
