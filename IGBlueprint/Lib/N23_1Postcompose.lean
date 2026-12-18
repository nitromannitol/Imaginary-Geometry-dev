import IGBlueprint.Lib.N23_1SphericalFiber

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann

/-- Postcomposition of an extended disk chart by a spherical
conformal homeomorphism preserves extended uniformization.
The old coordinate pole is removable when the new coordinate is finite. -/
theorem extended_postcompose {f : SphereMap} {U : Region} (hf : Extended f disc U)
    {M : Sph ≃ₜ Sph} (hMh : ∀ z : ℂ, M (pt z) ≠ pole → HoloAt M z) :
    Extended (M ∘ f) disc (M '' U) := by
  obtain ⟨⟨hD,hU,hbij,hC,hhol⟩,hcl⟩ := hf
  refine ⟨⟨hD,⟨M.isOpenMap U hU.1,hU.2.image M M.continuous.continuousOn⟩,
    M.injective.injOn.bijOn_image.comp hbij,M.continuous.comp_continuousOn hC,?_⟩,
    M.continuous.comp_continuousOn hcl⟩
  let G := value ∘ M ∘ f ∘ pt
  have hFca {z : ℂ} (hz : pt z ∈ disc) : ContinuousAt f (pt z) :=
    hC.continuousAt (hD.1.mem_nhds hz)
  have hGca {z : ℂ} (hz : pt z ∈ disc) (hp : M (f (pt z)) ≠ pole) : ContinuousAt G z := by
    have hpt := SectorSeparation.pt_value_of_ne hp
    have hv : ContinuousAt value (M (f (pt z))) := by rw [← hpt]; exact continuousAt_value _
    have hMfc : ContinuousAt ((M : Sph → Sph) ∘ f) (pt z) := M.continuous.continuousAt.comp (hFca hz)
    have hQ : ContinuousAt ((M : Sph → Sph) ∘ f ∘ pt) z := hMfc.comp OnePoint.continuous_coe.continuousAt
    change ContinuousAt (value ∘ ((M : Sph → Sph) ∘ f ∘ pt)) z
    exact ContinuousAt.comp (g := value) (f := (M : Sph → Sph) ∘ f ∘ pt) hv hQ
  have hGd {z : ℂ} (hz : pt z ∈ disc) (hp : f (pt z) ≠ pole)
      (hq : M (f (pt z)) ≠ pole) : DifferentiableAt ℂ G z := by
    have hpt := SectorSeparation.pt_value_of_ne hp
    exact HoloAt.comp (hhol z hz hp) (hFca hz) hpt.symm (hMh _ (hpt.symm ▸ hq))
  intro z hz hp
  change DifferentiableAt ℂ G z
  by_cases he : f (pt z) = pole
  · have hc := M.continuous.continuousAt.comp (hFca hz)
    have hc' : ContinuousAt ((M : Sph → Sph) ∘ f ∘ pt) z := hc.comp OnePoint.continuous_coe.continuousAt
    have hn : ∀ᶠ u in 𝓝 z, M (f (pt u)) ≠ pole :=
      hc'.preimage_mem_nhds (isOpen_ne.mem_nhds hp)
    have hD' : ∀ᶠ u in 𝓝 z, pt u ∈ disc :=
      OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (hD.1.mem_nhds hz)
    apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
      (hGca hz hp)).differentiableAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn,mem_nhdsWithin_of_mem_nhds hD',
      self_mem_nhdsWithin] with u hu huD hne
    apply hGd huD _ hu
    intro h
    exact hne (OnePoint.coe_injective (hbij.injOn huD hz (h.trans he.symm)))
  · exact hGd hz he hp

/-- A Möbius coordinate putting a nonzero finite observer at infinity
and keeping the original seed at zero. -/
def observerMob (o : ℂ) : Sph ≃ₜ Sph :=
  (toPole o).trans (shiftH (-value (toPole o (pt 0))))

theorem observerMob_pole (o : ℂ) : observerMob o (pt o) = pole := by
  change shiftH _ (toPole o (pt o)) = pole
  rw [toPole_self,shiftH_pole]

theorem observerMob_zero {o : ℂ} (ho : o ≠ 0) : observerMob o (pt 0) = pt 0 := by
  have hne : toPole o (pt 0) ≠ pole := by
    intro h
    exact ho (OnePoint.coe_injective ((toPole o).injective (h.trans (toPole_self o).symm))).symm
  have hpt := SectorSeparation.pt_value_of_ne hne
  change shiftH (-value (toPole o (pt 0))) (toPole o (pt 0)) = pt 0
  calc
    _ = shiftH (-value (toPole o (pt 0))) (pt (value (toPole o (pt 0)))) := congrArg _ hpt.symm
    _ = pt 0 := by rw [shiftH_pt,add_neg_cancel]

theorem observerMob_symm_holo (o z : ℂ) (hz : (observerMob o).symm (pt z) ≠ pole) :
    HoloAt (observerMob o).symm z := by
  let c := value (toPole o (pt 0))
  have hform : (observerMob o).symm = (shiftH c).trans (toPole o).symm := by
    change ((shiftH (-c)).symm).trans (toPole o).symm = _
    rw [shiftH_symm,neg_neg]
  have hn : z+c ≠ 0 := by
    intro h
    rw [hform,Homeomorph.trans_apply,shiftH_pt,h,toPole_symm_zero] at hz
    exact hz rfl
  rw [hform]
  change HoloAt ((toPole o).symm ∘ shiftH c) z
  exact HoloAt.comp (holoAt_shiftH c z) (shiftH c).continuous.continuousAt
    (shiftH_pt c z) (holoAt_toPole_symm o hn)

end IGBlueprint.Lib.N23_1
