import IGBlueprint.Lib.N28_2RelativeAnnulusPhase

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A single fixed physical seed ball and a positive lower
bound on its compact annulus provide all constants required for
the earlier marked-cut normalization. -/
theorem seed_annulus_constants {U O : Set ℂ} (hO : IsOpen O) (hOU : O⊆U)
    (hU : IsOpen U) (h0 : (0:ℂ)∈O) {F D₀ K : ℂ→ℂ}
    (hF : ContinuousOn F U) (hFi : InjOn F U) (hF0 : F 0=0)
    (hD : ContinuousOn D₀ U) (hK : ContinuousOn K U) (hDK : D₀ 0=K 0) :
    ∃ δ>0,∃ c>0,closedBall (0:ℂ) (2*δ)⊆O ∧
      (∀ z∈closedBall (0:ℂ) (2*δ),|(D₀ z-K z).im|≤π/2) ∧
      ∀ z∈closedBall (0:ℂ) (2*δ),δ/2≤‖z‖→c≤‖F z‖ := by
  have hC : ContinuousAt (fun z=>(D₀ z-K z).im) 0 :=
    Complex.continuous_im.continuousAt.comp ((hD.continuousAt (hU.mem_nhds (hOU h0))).sub
      (hK.continuousAt (hU.mem_nhds (hOU h0))))
  have hNear : {z : ℂ| |(D₀ z-K z).im|≤π/2}∈𝓝 0 := by
    have h := hC.tendsto.eventually (Icc_mem_nhds (by rw [hDK,sub_self,Complex.zero_im];linarith [Real.pi_pos])
      (by rw [hDK,sub_self,Complex.zero_im];positivity))
    filter_upwards [h] with z hz
    exact abs_le.2 hz
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.1 ((hO.mem_nhds h0).inter hNear)
  let δ := r/4
  have hδ : 0<δ := by dsimp [δ];positivity
  have hSmall : closedBall (0:ℂ) (2*δ)⊆ball 0 r := closedBall_subset_ball (by dsimp [δ];linarith)
  have hB : closedBall (0:ℂ) (2*δ)⊆O := fun z hz=>(hBall (hSmall hz)).1
  let C := closedBall (0:ℂ) (2*δ) \ ball 0 (δ/2)
  have hCpt : IsCompact C := isCompact_closedBall.diff isOpen_ball
  have hCne : C.Nonempty := ⟨(δ:ℂ),⟨mem_closedBall_zero_iff.2 (by
    rw [Complex.norm_real,Real.norm_of_nonneg hδ.le];linarith),fun hz=>by
      have he := mem_ball_zero_iff.1 hz
      rw [Complex.norm_real,Real.norm_of_nonneg hδ.le] at he
      linarith⟩⟩
  obtain ⟨z,hz,hMin⟩ := hCpt.exists_isMinOn hCne (hF.norm.mono (fun z hz=>hOU (hB hz.1)))
  have hz0 : z≠0 := by
    intro he
    exact hz.2 (he.symm ▸ mem_ball_self (by positivity))
  have hFne : F z≠0 := fun he=>hz0 (hFi (hOU (hB hz.1)) (hOU h0) (he.trans hF0.symm))
  exact ⟨δ,hδ,‖F z‖,norm_pos_iff.2 hFne,hB,fun z hz=>(hBall (hSmall hz)).2,
    fun w hw hLower=>hMin (show w∈C from ⟨hw,fun h=>not_lt_of_ge hLower (mem_ball_zero_iff.1 h)⟩)⟩

end IGBlueprint.Lib.N28_2
