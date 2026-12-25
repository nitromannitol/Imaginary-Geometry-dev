import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.CurveBorel
import InteractingSLE.Foundations.Topology.PathComplement.Torhorst
import MoT.S31TB

/-!
# 31.Top, part C: from the plane to the sphere

A point off `K` is moved to `∞` by a homeomorphism of the sphere. All other components then lie in one disk of the plane.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Topology IGBlueprint

namespace MoT.S31T

theorem isOpenEmbedding_pt : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe

/-- Components of plane sets are components in the sphere. -/
theorem image_comp {B : Set ℂ} {z : ℂ} (hz : z ∈ B) :
    pt '' connectedComponentIn B z = connectedComponentIn (pt '' B) (pt z) := by
  apply Subset.antisymm
  · exact (isPreconnected_connectedComponentIn.image _ isOpenEmbedding_pt.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hz)) (image_mono (connectedComponentIn_subset _ _))
  · have hsub := connectedComponentIn_subset (pt '' B) (pt z)
    have hp : pole ∉ connectedComponentIn (pt '' B) (pt z) := fun h => by
      obtain ⟨w, -, hw⟩ := hsub h
      exact OnePoint.coe_ne_infty w hw
    have hm : pt z ∈ connectedComponentIn (pt '' B) (pt z) := mem_connectedComponentIn (mem_image_of_mem _ hz)
    have hc := Lib.SphereTopology.isConnected_preimage_pt ⟨⟨_, hm⟩, isPreconnected_connectedComponentIn⟩ hp
    rw [← Lib.SphereTopology.image_preimage_pt hp]
    refine image_mono (hc.isPreconnected.subset_connectedComponentIn hm fun w hw => ?_)
    obtain ⟨w', hw', h⟩ := hsub hw
    exact isOpenEmbedding_pt.injective h ▸ hw'

/-- A component of the complement of a bounded plane set which misses `∞` lies in the disk. -/
theorem comp_subset_ball {K : Set ℂ} {R : ℝ} (hR : K ⊆ ball 0 R) {x : Sph}
    (hp : pole ∉ connectedComponentIn (pt '' K)ᶜ x) : pt ⁻¹' connectedComponentIn (pt '' K)ᶜ x ⊆ closedBall 0 R := by
  intro z hz
  by_contra hzR
  rw [mem_closedBall_zero_iff, not_le] at hzR
  let T : Set ℂ := {w | R < ‖w‖}
  have hT : IsPreconnected (pt '' T) := (QuantumZipper.CA.Topo.isPreconnected_setOf_lt_norm R).image _
    isOpenEmbedding_pt.continuous.continuousOn
  have hcl : pole ∈ closure (pt '' T) := by
    have h1 : Filter.Tendsto pt (Bornology.cobounded ℂ) (𝓝 pole) := by
      have := OnePoint.tendsto_coe_infty (X := ℂ)
      rwa [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at this
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Bornology.isBounded_def.1 (isBounded_closedBall (x := (0 : ℂ)) (r := R))] with w hw
    exact mem_image_of_mem _ (show R < ‖w‖ by simpa using hw)
  have hT' : IsPreconnected (insert pole (pt '' T)) :=
    hT.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
  have hsub : insert pole (pt '' T) ⊆ (pt '' K)ᶜ := by
    rintro _ (rfl | ⟨w, hw, rfl⟩) ⟨k, hk, h⟩
    · exact OnePoint.coe_ne_infty k h
    · rw [isOpenEmbedding_pt.injective h] at hk
      have := mem_ball_zero_iff.1 (hR hk)
      exact lt_asymm this hw
  have := hT'.subset_connectedComponentIn (mem_insert_of_mem _ (mem_image_of_mem pt (show z ∈ T from hzR))) hsub
  rw [← connectedComponentIn_eq hz] at this
  exact hp (this (mem_insert _ _))

/-- **31.Top, read by any continuous map** `f` of the sphere into a metric space: only finitely many components of `Kᶜ` have
images with two points at distance more than `δ`. -/
theorem finite_comps_image {Y : Type*} [PseudoMetricSpace Y] {K : Set Sph} (hK : IsCompact K) [LocallyConnectedSpace K]
    {f : Sph → Y} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    {U | IsComp Kᶜ U ∧ ∃ x ∈ U, ∃ y ∈ U, δ < dist (f x) (f y)}.Finite := by
  classical
  by_cases hne : ∃ p, p ∉ K
  swap
  · convert Set.finite_empty
    ext U
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨⟨z, hz, -⟩, -⟩
    exact hne ⟨z, hz⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨e, he⟩ : ∃ e : Sph ≃ₜ Sph, e p = pole := by
    induction p using OnePoint.rec with
    | infty => exact ⟨Homeomorph.refl _, rfl⟩
    | coe a => exact ⟨Lib.SphereTopology.toPole a, Lib.SphereTopology.toPole_self a⟩
  have hpe : pole ∉ e '' K := by
    rintro ⟨k, hk, h⟩
    exact hp (e.injective (h.trans he.symm) ▸ hk)
  -- the plane compactum
  let K' : Set ℂ := pt ⁻¹' (e '' K)
  have hK'i : pt '' K' = e '' K := Lib.SphereTopology.image_preimage_pt hpe
  have hchoose : ∀ k : K, ∃ z : ℂ, pt z = e k := fun k => by
    have : e k ∈ pt '' K' := hK'i ▸ mem_image_of_mem e k.2
    exact ⟨this.choose, this.choose_spec.2⟩
  choose g hg using hchoose
  have hgc : Continuous g := by
    rw [isOpenEmbedding_pt.isInducing.continuous_iff]
    have : pt ∘ g = fun k : K => e k := funext hg
    rw [this]
    exact e.continuous.comp continuous_subtype_val
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hrg : range g = K' := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, k.2, (hg k).symm⟩
    · rintro ⟨k, hk, h⟩
      exact ⟨⟨k, hk⟩, isOpenEmbedding_pt.injective ((hg _).trans h)⟩
  have hK'c : IsCompact K' := hrg ▸ isCompact_range hgc
  have : LocallyConnectedSpace K' := hrg ▸ InteractingSLE.locallyConnectedSpace_range hgc
  obtain ⟨R, hR⟩ := hK'c.isBounded.subset_ball (0 : ℂ)
  -- the metric
  have huc := (isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous
    ((hf.comp (e.symm.continuous.comp isOpenEmbedding_pt.continuous)).continuousOn)
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ
  have hfin := finite_plane hK'c R (half_pos hη)
  refine ((finite_singleton (connectedComponentIn Kᶜ p)).union
    (Set.Finite.of_injOn (f := fun U : Set Sph => pt ⁻¹' (e '' U))
      (s := {U | (IsComp Kᶜ U ∧ ∃ x ∈ U, ∃ y ∈ U, δ < dist (f x) (f y)) ∧ p ∉ U}) ?_ ?_ hfin)).subset ?_
  · rintro U ⟨⟨hU, x, hx, y, hy, hxy⟩, hpU⟩
    have hpU' : pole ∉ e '' U := by
      rintro ⟨k, hk, h⟩
      exact hpU (e.injective (h.trans he.symm) ▸ hk)
    obtain ⟨a, ha, haU⟩ := Lib.SphereTopology.isComp_image e hU
    rw [e.image_compl, ← hK'i] at ha haU
    have hmem : ∀ u ∈ U, ∃ z : ℂ, pt z = e u := fun u hu => by
      have : e u ∈ pt '' (pt ⁻¹' (e '' U)) := by
        rw [Lib.SphereTopology.image_preimage_pt hpU']; exact mem_image_of_mem e hu
      exact ⟨this.choose, this.choose_spec.2⟩
    have hball : pt ⁻¹' (e '' U) ⊆ closedBall 0 R := by
      rw [haU] at hpU' ⊢
      exact comp_subset_ball hR hpU'
    obtain ⟨x', hx'⟩ := hmem x hx
    obtain ⟨y', hy'⟩ := hmem y hy
    have hxm : x' ∈ pt ⁻¹' (e '' U) := ⟨x, hx, hx'.symm⟩
    have hym : y' ∈ pt ⁻¹' (e '' U) := ⟨y, hy, hy'.symm⟩
    refine ⟨⟨x', ?_, ?_⟩, hball, x', hxm, y', hym, ?_⟩
    · intro h
      have h1 : pt x' ∈ (pt '' K')ᶜ := by
        have := hxm
        rw [haU] at this
        exact connectedComponentIn_subset _ _ this
      exact h1 (mem_image_of_mem _ h)
    · have hxK : x' ∈ K'ᶜ := fun h => by
        have h1 : pt x' ∈ (pt '' K')ᶜ := by
          have := hxm
          rw [haU] at this
          exact connectedComponentIn_subset _ _ this
        exact h1 (mem_image_of_mem _ h)
      apply Subset.antisymm
      · refine (Lib.SphereTopology.isConnected_preimage_pt ?_ hpU').isPreconnected.subset_connectedComponentIn hxm ?_
        · rw [haU]
          exact ⟨⟨a, mem_connectedComponentIn ha⟩, isPreconnected_connectedComponentIn⟩
        · intro w hw h
          have h1 : pt w ∈ connectedComponentIn (pt '' K')ᶜ a := haU ▸ hw
          exact connectedComponentIn_subset _ _ h1 (mem_image_of_mem _ h)
      · rw [← image_subset_iff, haU]
        have h1 : pt x' ∈ connectedComponentIn (pt '' K')ᶜ a := haU ▸ hxm
        rw [connectedComponentIn_eq h1]
        refine (isPreconnected_connectedComponentIn.image _ isOpenEmbedding_pt.continuous.continuousOn).subset_connectedComponentIn
          (mem_image_of_mem _ (mem_connectedComponentIn hxK)) ?_
        rintro _ ⟨w, hw, rfl⟩ ⟨k, hk, h⟩
        exact connectedComponentIn_subset _ _ hw (isOpenEmbedding_pt.injective h ▸ hk)
    · by_contra hlt
      have := hu x' (hball hxm) y' (hball hym) (by linarith)
      simp only [Function.comp_apply, hx', hy', Homeomorph.symm_apply_apply] at this
      linarith
  · intro U hU V hV hUV
    have hpole : ∀ W : Set Sph, p ∉ W → pole ∉ e '' W := by
      rintro W hW ⟨k, hk, h⟩
      exact hW (e.injective (h.trans he.symm) ▸ hk)
    have h1 := congrArg (image pt) hUV
    simp only at h1
    rw [Lib.SphereTopology.image_preimage_pt (hpole U hU.2), Lib.SphereTopology.image_preimage_pt (hpole V hV.2)] at h1
    exact e.injective.image_injective h1
  · rintro U hU
    by_cases hpU : p ∈ U
    · left
      obtain ⟨a, -, rfl⟩ := hU.1
      exact connectedComponentIn_eq hpU
    · exact Or.inr ⟨hU, hpU⟩

/-- The disjoint union of two locally connected spaces is locally connected. -/
theorem locallyConnectedSpace_sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [LocallyConnectedSpace X]
    [LocallyConnectedSpace Y] : LocallyConnectedSpace (X ⊕ Y) := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  rintro (x | y) U hU
  · obtain ⟨V, hV, hVo, hxV, hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› x _
      (continuous_inl.continuousAt.preimage_mem_nhds hU)
    exact ⟨Sum.inl '' V, image_subset_iff.2 hV, isOpenMap_inl _ hVo, mem_image_of_mem _ hxV,
      hVc.image _ continuous_inl.continuousOn⟩
  · obtain ⟨V, hV, hVo, hxV, hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› y _
      (continuous_inr.continuousAt.preimage_mem_nhds hU)
    exact ⟨Sum.inr '' V, image_subset_iff.2 hV, isOpenMap_inr _ hVo, mem_image_of_mem _ hxV,
      hVc.image _ continuous_inr.continuousOn⟩

/-- A continuous image of a compact locally connected space in the sphere is locally connected. -/
theorem locallyConnectedSpace_range_sph {X : Type*} [TopologicalSpace X] [CompactSpace X] [LocallyConnectedSpace X]
    {f : X → Sph} (hf : Continuous f) : LocallyConnectedSpace (range f) :=
  (hf.rangeFactorization.isClosedMap.isQuotientMap hf.rangeFactorization
    rangeFactorization_surjective).isCoinducing.locallyConnectedSpace

end MoT.S31T
