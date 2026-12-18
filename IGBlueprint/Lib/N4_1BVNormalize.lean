import IGBlueprint.Lib.N4_1BVEnlarge
import IGBlueprint.Lib.SphereRiemann

/-! The complementary component of a nondegenerate spherical contact cluster admits a
round disk coordinate. Compact subsets of that disk have compact spherical preimages
inside the component, so escaping along the original contact forces unit modulus. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric Function

namespace IGBlueprint.Lib.N4_1BVNormalize

open IGBlueprint IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann
open IGBlueprint.Lib.N4_1BVCluster IGBlueprint.Lib.N4_1BVNonconstant

/-- Normalize a complementary component of a spherical continuum. The finite-plane
restriction of its round coordinate is a conformal injection, and compact sets in the
round disk have compact spherical preimages in the component. -/
theorem exists_round_coordinate {S E : Set Sph} (hS : IsClosed S) (hSc : IsConnected S)
    (hSnt : S.Nontrivial) (hE : IsComp Sᶜ E) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (pt ⁻¹' E) ∧ InjOn ψ (pt ⁻¹' E) ∧
      MapsTo ψ (pt ⁻¹' E) (ball (0 : ℂ) 1) ∧
      ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ∃ L : Set Sph, IsCompact L ∧ L ⊆ E ∧
        ∀ z : ℂ, pt z ∈ E → ψ z ∈ K → pt z ∈ L := by
  obtain ⟨a,ha⟩ := exists_pt_mem hSnt
  let U := pt ⁻¹' (toPole a '' E)
  obtain ⟨hUo,hUc,hUs⟩ := isSimplyConnected_toPole hS hSc ha hE
  have hUne : U ≠ univ := by
    obtain ⟨p,hp,q,hq,hpq⟩ := hSnt
    obtain ⟨w,hw,hwne⟩ : ∃ w ∈ S, w ≠ pt a := by
      by_cases h : p = pt a
      · exact ⟨q,hq,fun hq' => hpq (h.trans hq'.symm)⟩
      · exact ⟨p,hp,h⟩
    have hn : toPole a w ≠ pole := fun h => hwne ((toPole a).injective (h.trans (toPole_self a).symm))
    obtain ⟨v,hv⟩ : ∃ v : ℂ, pt v = toPole a w := by
      induction e : toPole a w using OnePoint.rec with
      | infty => exact (hn e).elim
      | coe v => exact ⟨v,rfl⟩
    intro hU
    have hvU : v ∈ U := hU.symm ▸ mem_univ v
    obtain ⟨w',hw',he⟩ := hvU
    have : w' = w := (toPole a).injective (he.trans hv)
    exact isComp_subset hE (this ▸ hw') hw
  obtain ⟨z₀,hz₀⟩ := hUc.1
  obtain ⟨φ,⟨hφ,-,-⟩,hInv,-,-⟩ := InteractingSLE.exists_isConformalBijection_ball_and_inv hUo hUc hUs hUne hz₀
  let ψ := fun z => φ ((z-a)⁻¹)
  have hne (z : ℂ) (hz : pt z ∈ E) : z ≠ a := fun h => isComp_subset hE (h ▸ hz) ha
  have hpt (z : ℂ) (hz : pt z ∈ E) : pt ((z-a)⁻¹) = toPole a (pt z) := by
    rw [toPole_apply_pt,invert_pt_of_ne (sub_ne_zero.2 (hne z hz))]
  have hmap (z : ℂ) (hz : pt z ∈ E) : (z-a)⁻¹ ∈ U := by
    change pt ((z-a)⁻¹) ∈ toPole a '' E
    rw [hpt z hz]
    exact mem_image_of_mem _ hz
  have hψ : DifferentiableOn ℂ ψ (pt ⁻¹' E) := by
    intro z hz
    have hdφ := hφ.1.differentiableAt (hUo.mem_nhds (hmap z hz))
    have hd := (differentiableAt_inv (𝕜 := ℂ) (sub_ne_zero.2 (hne z hz))).comp z
      (differentiableAt_id.sub_const a)
    exact (hdφ.comp z hd).differentiableWithinAt
  have hψi : InjOn ψ (pt ⁻¹' E) := by
    intro x hx y hy he
    apply OnePoint.coe_injective (X := ℂ)
    apply (toPole a).injective
    change (toPole a) (pt x) = (toPole a) (pt y)
    rw [← hpt x hx,← hpt y hy]
    exact congrArg pt (hφ.2.injOn (hmap x hx) (hmap y hy) he)
  have hψm : MapsTo ψ (pt ⁻¹' E) (ball 0 1) := fun z hz => hφ.2.mapsTo (hmap z hz)
  refine ⟨ψ,hψ,hψi,hψm,?_⟩
  intro K hK hKc
  let τ := (toPole a).symm ∘ pt ∘ invFunOn φ U
  have hτ : ContinuousOn τ K := (toPole a).symm.continuous.comp_continuousOn
    (OnePoint.continuous_coe.comp_continuousOn (hInv.1.continuousOn.mono hK))
  refine ⟨τ '' K,hKc.image_of_continuousOn hτ,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    have h := hInv.2.mapsTo (hK hw)
    obtain ⟨z,hz,hze⟩ := h
    change (toPole a).symm (pt (invFunOn φ U w)) ∈ E
    rw [← hze,Homeomorph.symm_apply_apply]
    exact hz
  · intro z hz hψK
    refine ⟨ψ z,hψK,?_⟩
    change (toPole a).symm (pt (invFunOn φ U (φ ((z-a)⁻¹)))) = pt z
    rw [hφ.2.injOn.leftInvOn_invFunOn (hmap z hz),hpt z hz,Homeomorph.symm_apply_apply]

/-- The normalized map tends to unit modulus on a real collar whose cluster set is
contained in the exterior of the enlarged component. -/
theorem norm_limit_of_contact_cluster {f ψ : ℂ → ℂ} {S E : Set Sph} {l r t δ : ℝ}
    (hdis : Disjoint S E) (ht : t ∈ Ioo l r) (hδ : 0 < δ)
    (hm : MapsTo (pt ∘ f) (contactStrip l r δ) E)
    (hψ : MapsTo ψ (pt ⁻¹' E) (ball (0 : ℂ) 1))
    (hproper : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ∃ L : Set Sph, IsCompact L ∧ L ⊆ E ∧
      ∀ z : ℂ, pt z ∈ E → ψ z ∈ K → pt z ∈ L)
    (hcluster : ∀ U : Set Sph, IsOpen U → S ⊆ U → ∃ ρ > 0, MapsTo (pt ∘ f) (contactStrip l r ρ) U) :
    Tendsto (fun z => ‖ψ (f z)‖) (𝓝[H] (t : ℂ)) (𝓝 1) := by
  have hstrip (ρ : ℝ) (hρ : 0 < ρ) : ∀ᶠ z in 𝓝[H] (t : ℂ), z ∈ contactStrip l r ρ := by
    have hre : Tendsto Complex.re (𝓝 (t : ℂ)) (𝓝 t) := by simpa only [ofReal_re] using continuous_re.tendsto (t : ℂ)
    have him : Tendsto Complex.im (𝓝 (t : ℂ)) (𝓝 0) := by simpa only [ofReal_im] using continuous_im.tendsto (t : ℂ)
    filter_upwards [nhdsWithin_le_nhds (hre.eventually (Ioo_mem_nhds ht.1 ht.2)),
      nhdsWithin_le_nhds (him.eventually (Iio_mem_nhds hρ)),self_mem_nhdsWithin] with z hz hzi hH
    exact ⟨hz.1.le,hz.2.le,hH,hzi⟩
  have hupper : ∀ᶠ z in 𝓝[H] (t : ℂ), ‖ψ (f z)‖ ≤ 1 := by
    filter_upwards [hstrip δ hδ] with z hz
    exact (mem_ball_zero_iff.1 (hψ (hm hz))).le
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro s hs
    by_cases hneg : s < 0
    · exact Eventually.of_forall fun z => hneg.trans_le (norm_nonneg _)
    · have hs0 : 0 ≤ s := le_of_not_gt hneg
      obtain ⟨L,hLc,hLE,hL⟩ := hproper (closedBall (0 : ℂ) s) (closedBall_subset_ball hs) (isCompact_closedBall _ _)
      have hS : S ⊆ Lᶜ := fun p hp hpL => disjoint_left.1 hdis hp (hLE hpL)
      obtain ⟨ρ,hρ,havoid⟩ := hcluster Lᶜ hLc.isClosed.isOpen_compl hS
      filter_upwards [hstrip δ hδ,hstrip ρ hρ] with z hz hz'
      by_contra! hnorm
      exact havoid hz' (hL (f z) (hm hz) (mem_closedBall_zero_iff.2 hnorm))
  · intro s hs
    exact hupper.mono fun z hz => hz.trans_lt hs

end IGBlueprint.Lib.N4_1BVNormalize
