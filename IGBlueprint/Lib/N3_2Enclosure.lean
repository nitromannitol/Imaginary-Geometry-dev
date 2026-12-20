import IGBlueprint.Lib.N3_2Disks

/-! The holder arc and base bound the whole disk in the bounded plane
coordinate, even for a disk with an endpoint at infinity. -/
set_option autoImplicit false
noncomputable section
open Metric Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open N4_5D N4_5E N6_6Region

theorem tsph_image_open {U : Set Sph} (hU : IsOpen U) (h : U ⊆ closure half) :
    IsOpen (Tsph '' U) := by
  have he : Tsph '' U = (fun z : ℂ => Θ (pt z)) ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      change Θ (pt (Tsph w)) ∈ U
      rwa [N4_5H.ΘT (h hw)]
    · intro hz
      have h' := N4_5H.ΘT (h hz)
      exact ⟨_,hz,OnePoint.coe_injective (Θ.injective h')⟩
  rw [he]
  exact hU.preimage (Θ.continuous.comp OnePoint.continuous_coe)

theorem disk_estimate {c : Curve} {p : Pocket} (hp : p.ofChord c) {z : ℂ} {r : ℝ}
    (hb : ∀ w ∈ p.base, dist (Tsph w) z < r)
    (ha : ∀ t ∈ Icc p.first p.last, dist (Tsph (c.run t)) z < r) :
    ∀ w ∈ closure (onSphere p.dom), dist (Tsph w) z < r := by
  intro w hw
  have h : onSphere p.dom ⊆ closure half := (dom_in hp).trans (sdiff_subset.trans subset_closure)
  have h' : closure (onSphere p.dom) ⊆ closure half := closure_minimal h isClosed_closure
  have hcont : ContinuousOn Tsph (closure (onSphere p.dom)) :=
    fun q hq => (continuousAt_Tsph (h' hq)).continuousWithinAt
  obtain ⟨v,hv,hmax⟩ := isClosed_closure.isCompact.exists_isMaxOn ⟨w,hw⟩
    (continuous_dist.comp_continuousOn (hcont.prodMk (continuousOn_const (c := z))))
  refine (hmax hw).trans_lt ?_
  rcases closed_cases hp hv with hd|hd|⟨t,ht,rfl⟩
  · have hi : Tsph v ∈ interior (closedBall z (dist (Tsph v) z)) := by
      refine interior_maximal ?_ (tsph_image_open (dom_region hp).1 h) (mem_image_of_mem _ hd)
      rintro _ ⟨q,hq,rfl⟩
      exact mem_closedBall.2 (hmax (subset_closure hq))
    rw [interior_closedBall',mem_ball] at hi
    exact (lt_irrefl _ hi).elim
  · exact hb _ hd
  · exact ha _ ht

end IGBlueprint.Lib.N3_2
