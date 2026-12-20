import IGBlueprint.Lib.N15_4HitEvent
import IGBlueprint.Lib.N5_4MappedPrefix
import IGBlueprint.Lib.N5_2L

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N15_4

open IGBlueprint

/-- The confined-hit predicate is invariant under an injective continuous
coordinate change, with the target and tube read in that coordinate. -/
theorem hit_map_iff {c : Curve} {F : SphereMap} (hF : Continuous F) (hi : Function.Injective F)
    (hne : ¬ c.trace.Subsingleton) {K T : Set Sph} :
    (∃ t ∈ unitInterval, (c.map F).run t ∈ K ∧ (c.map F).run '' Icc 0 t ⊆ T) ↔
    (∃ t ∈ unitInterval, c.run t ∈ F ⁻¹' K ∧ c.run '' Icc 0 t ⊆ F ⁻¹' T) := by
  obtain ⟨hm,hc,hs,h0,h1,hr,hp⟩ := N5_4.mapped_prefix_clock
    (show IsCompact (univ : Set Sph) from isCompact_univ) (subset_univ c.trace) hF.continuousOn hi.injOn hne
  let p := N17_2Chart.comp F c.rep hF.continuousOn (fun _ => mem_univ _)
  let φ := N4_3Rep.Phi p
  change StrictMono φ at hm
  change Function.Surjective φ at hs
  change φ 0=0 at h0
  change ∀ u : unitInterval, (c.map F).run (φ u) = F (c.run u) at hr
  have hprefix (u : unitInterval) :
      (c.map F).run '' Icc 0 (φ u : ℝ) = F '' (c.run '' Icc 0 (u : ℝ)) := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      have htI : t ∈ unitInterval := ⟨ht.1,ht.2.trans (φ u).property.2⟩
      obtain ⟨v,hv⟩ := hs ⟨t,htI⟩
      have hvu : v ≤ u := hm.le_iff_le.mp (by change (φ v : ℝ) ≤ φ u; rw [hv]; exact ht.2)
      refine ⟨c.run v,⟨v,⟨v.property.1,hvu⟩,rfl⟩,?_⟩
      rw [←hr v,hv]
    · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
      have htI : t ∈ unitInterval := ⟨ht.1,ht.2.trans u.property.2⟩
      let v : unitInterval := ⟨t,htI⟩
      exact ⟨φ v,⟨(φ v).property.1,hm.monotone ht.2⟩,hr v⟩
  constructor
  · rintro ⟨t,ht,hK,hT⟩
    obtain ⟨u,hu⟩ := hs ⟨t,ht⟩
    refine ⟨u,u.property,?_,?_⟩
    · change F (c.run u) ∈ K
      rwa [←hr u,hu]
    · rw [←image_subset_iff,←hprefix u,hu]
      exact hT
  · rintro ⟨t,ht,hK,hT⟩
    let u : unitInterval := ⟨t,ht⟩
    refine ⟨φ u,(φ u).property,?_,?_⟩
    · rw [hr u]
      exact hK
    · rw [hprefix u,image_subset_iff]
      exact hT

end IGBlueprint.Lib.N15_4
