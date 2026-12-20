import IGBlueprint.Lib.N5_4ChartInTube
import IGBlueprint.Lib.LiftedFuture

/-! The inverse of the normalized Jordan corridor chart on the closed
spherical half-plane. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Filter Function
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N5_4

/-- Extend the pole to the spherical boundary and invert the resulting
continuous bijection on the compact Jordan closure. -/
theorem exists_inverse_chart {U : Set ℂ} {Ψ : ℂ → ℂ} {y : ℂ}
    (hUo : IsOpen U) (hK : IsCompact (closure U)) (hy : y ∈ closure U) (hyU : y ∉ U)
    (hΨ : IsConformalBijection Ψ U H)
    (hc : ContinuousOn Ψ (closure U \ {y})) (hi : InjOn Ψ (closure U \ {y}))
    (hlim : Tendsto (fun z => ‖Ψ z‖) (𝓝[closure U \ {y}] y) atTop) :
    ∃ F : SphereMap, ContinuousOn F (closure half) ∧ InjOn F (closure half) ∧
      F '' closure half = pt '' closure U ∧ F pole = pt y ∧
      IsConformalBijection (localCoord F) H U ∧
      (∀ z ∈ closure U, z ≠ y → F (pt (Ψ z)) = pt z) := by
  let P (z : ℂ) : Sph := if z = y then pole else pt (Ψ z)
  have hPc : ContinuousOn P (closure U) := by
    intro z hz
    by_cases he : z = y
    · subst z
      rw [← continuousWithinAt_sdiff_self]
      change Tendsto P (𝓝[closure U \ {y}] y) (𝓝 (P y))
      have ht := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at ht
      have ht' : Tendsto (fun z => pt (Ψ z)) (𝓝[closure U \ {y}] y) (𝓝 pole) :=
        ht.comp (tendsto_norm_atTop_iff_cobounded.1 hlim)
      rw [show P y = pole by simp [P]]
      refine ht'.congr' ?_
      exact eventually_nhdsWithin_of_forall fun z hz => by simp [P,show z ≠ y from hz.2]
    · have hz' : z ∈ closure U \ {y} := ⟨hz,he⟩
      have h := OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (hc z hz')
      have h' : ContinuousWithinAt P (closure U \ {y}) z := by
        exact h.congr (fun v hv => by simp [P,pt,show v ≠ y from hv.2]) (by simp [P,pt,he])
      have hne : z ≠ y := he
      simpa only [ContinuousWithinAt,Ne.nhdsWithin_sdiff_singleton hne] using h'
  have hPi : InjOn P (closure U) := by
    intro u hu v hv he
    by_cases hu' : u = y <;> by_cases hv' : v = y
    · exact hu'.trans hv'.symm
    · simp [P,hu',hv',pole,pt] at he
    · simp [P,hu',hv',pole,pt] at he
    · exact hi ⟨hu,hu'⟩ ⟨hv,hv'⟩ (OnePoint.coe_injective (by simpa [P,pt,hu',hv'] using he))
  have hPu : P '' U = half := by
    have he : Set.EqOn P (pt ∘ Ψ) U := fun z hz => by
      simp [P,show z ≠ y from fun he => hyU (he ▸ hz)]
    rw [image_congr he,image_comp,hΨ.2.image_eq]
    rfl
  have hPcl : P '' closure U = closure half := by rw [image_closure_of_isCompact hK hPc,hPu]
  let Z : SphereMap := P ∘ value
  let K := pt '' closure U
  have hKc : IsCompact K := hK.image OnePoint.continuous_coe
  have hZc : ContinuousOn Z K := by
    intro s hs
    obtain ⟨z,hz,rfl⟩ := hs
    exact (hPc z hz).comp (N1_1.continuousAt_value z).continuousWithinAt
      (by rintro _ ⟨v,hv,rfl⟩; exact hv)
  have hZi : InjOn Z K := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    exact congrArg pt (hPi hu hv he)
  have hZim : Z '' K = closure half := by
    rw [show K = pt '' closure U from rfl,← image_comp]
    exact hPcl
  let F := invFunOn Z K
  have hF : LeftInvOn F Z K := hZi.leftInvOn_invFunOn
  have hFbi : BijOn F (closure half) K := by
    rw [← hZim]
    refine ⟨?_, invFunOn_injOn_image Z K, ?_⟩
    · rw [mapsTo_iff_image_subset,hZi.invFunOn_image subset_rfl]
    · exact (hZi.invFunOn_image subset_rfl).symm.subset
  have hFc : ContinuousOn F (closure half) := hZim ▸ LiftedFuture.continuousOn_invFunOn hKc hZc hZi
  have hFy : F pole = pt y := by
    have hh := hF (mem_image_of_mem pt hy)
    simpa [Z,P,value,pt] using hh
  have hFz (z : ℂ) (hz : z ∈ closure U) (hne : z ≠ y) : F (pt (Ψ z)) = pt z := by
    have hh := hF (mem_image_of_mem pt hz)
    simpa [Z,P,value,pt,hne] using hh
  refine ⟨F,hFc,hFbi.injOn,hFbi.image_eq,hFy,?_,hFz⟩
  have hInv := InteractingSLE.isConformalBijection_invFunOn hUo hΨ
  have heq : EqOn (localCoord F) (invFunOn Ψ U) H := by
    intro z hz
    let v := invFunOn Ψ U z
    have hv := hInv.2.mapsTo hz
    have hvz : Ψ v = z := invFunOn_eq (hΨ.2.surjOn hz)
    change value (F (pt z)) = v
    rw [← hvz,hFz v (subset_closure hv) (fun he => hyU (he ▸ hv))]
    rfl
  exact ⟨hInv.1.congr heq,hInv.2.congr heq.symm⟩

end IGBlueprint.Lib.N5_4
