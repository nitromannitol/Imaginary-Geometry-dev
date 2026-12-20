import IGBlueprint.S29Support
import InteractingSLE.Foundations.Loewner.ConformalImageSmallHull

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- The chosen exterior is the complement of the actual filled prefix. -/
theorem exterior_eq_fill {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    a.exterior t = H \ fillH (a.track t) := by
  exact Hydro.diff_epsilon_isFilling (N29_3.isCompact_image ha.1 t)

theorem prefix_hull {a : HalfPath} (ha : a.valid) (t : ℝ≥0) : IsHPHull (fillH (a.track t)) :=
  N29_3.isHPHull ha.1 ha.2.1 t

theorem exterior_open {a : HalfPath} (ha : a.valid) (t : ℝ≥0) : IsOpen (a.exterior t) := by
  rw [exterior_eq_fill ha]
  exact (prefix_hull ha t).isOpen

theorem exterior_antitone {a : HalfPath} (ha : a.valid) : Antitone a.exterior := by
  intro s t hst
  rw [exterior_eq_fill ha,exterior_eq_fill ha]
  exact diff_subset_diff_right (fillH_mono (image_mono (Icc_subset_Icc_right hst)))

/-- The actual forward chart is the mapping-out function of the filled prefix. -/
theorem actual_mapOut {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    IsMapOut (fillH (a.track t)) (a.g t) := by
  have hK := prefix_hull ha t
  obtain ⟨g,hg⟩ := hK.exists_isMapOut
  have hh := (n29_3 a ha).1 t
  rw [HalfPath.hydro,exterior_eq_fill ha] at hh
  have he : EqOn (a.g t) g (H \ fillH (a.track t)) :=
    fun z hz => N29_3M.localCoord_inverseOn_eq_of_isMapOut hK hh hg hz
  refine ⟨⟨hg.1.1.congr he, ?_⟩,?_⟩
  refine ⟨fun z hz => he hz ▸ hg.1.2.mapsTo hz,?_,?_⟩
  · intro z hz y hy hzy
    exact hg.1.2.injOn hz hy (by simpa only [←he hz,←he hy] using hzy)
  · intro z hz
    obtain ⟨y,hy,hyg⟩ := hg.1.2.surjOn hz
    exact ⟨y,hy,(he hy).trans hyg⟩
  · refine hg.2.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self (H \ fillH (a.track t)))] with z hz
    rw [he hz]

end IGBlueprint.Lib.N29_4
