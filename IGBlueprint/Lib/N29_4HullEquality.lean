import IGBlueprint.Lib.N29_4PositiveCap
import InteractingSLE.Foundations.Loewner.Capacity

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- Half-plane capacity is strictly increasing under proper hull inclusion. -/
theorem hull_eq_of_subset_of_hcap_eq {A B : HPHull} (hAB : A.1 ⊆ B.1) (he : A.hcap = B.hcap) :
    A.1 = B.1 := by
  obtain ⟨g,hg⟩ := A.2.exists_isMapOut
  let C : HPHull := ⟨g '' (B.1 \ A.1), hg.isHPHull_image A.2 B.2 hAB⟩
  have hc : C.hcap = 0 := by
    have h := HPHull.hcap_eq_add hAB hg
    change B.hcap = C.hcap+A.hcap at h
    linarith
  have hC := (HPHull.hcap_eq_zero_iff C).1 hc
  apply le_antisymm hAB
  intro z hz
  by_contra! hn
  have hp : g z ∈ C.1 := ⟨z,⟨hz,hn⟩,rfl⟩
  rw [hC] at hp
  exact hp

theorem actual_hull_eq_of_cap_eq {a : HalfPath} (ha : a.valid) {s t : ℝ≥0} (hst : s ≤ t)
    (he : a.cap s = a.cap t) : fillH (a.track s) = fillH (a.track t) := by
  let A : HPHull := ⟨_,prefix_hull ha s⟩
  let B : HPHull := ⟨_,prefix_hull ha t⟩
  apply hull_eq_of_subset_of_hcap_eq (A := A) (B := B)
    (fillH_mono (image_mono (Icc_subset_Icc_right hst)))
  have hA : A.hcap = 2*(a.cap s : ℝ) := (N29_3.two_mul_eq_hcap ha.1 ((n29_3 a ha).1 s) A.2).symm
  have hB : B.hcap = 2*(a.cap t : ℝ) := (N29_3.two_mul_eq_hcap ha.1 ((n29_3 a ha).1 t) B.2).symm
  rw [hA,hB,he]

theorem actual_map_flat {a : HalfPath} (ha : a.valid) {s t : ℝ≥0} (hst : s ≤ t)
    (he : a.cap s = a.cap t) {z : ℂ} (hz : z ∈ a.exterior t) : a.g s z = a.g t z := by
  have h := actual_hull_eq_of_cap_eq ha hst he
  have hs := actual_mapOut ha s
  rw [h] at hs
  exact IsMapOut.eqOn (prefix_hull ha t) hs (actual_mapOut ha t) (by change z ∈ H \ fillH (a.track t); rwa [←exterior_eq_fill ha])

end IGBlueprint.Lib.N29_4
