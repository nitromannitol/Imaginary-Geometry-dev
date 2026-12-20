import IGBlueprint.Lib.N59_2HydroFreeAccess
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N59_2
open InteractingSLE

theorem free_right_ray_range {K : Set ℂ} {g : ℂ→ℂ} (hK : IsHPHull K)
    (hg : IsMapOut K g) {x : ℝ}
    (hfree : ∀ t∈Ici x,∃ ρ>0,Disjoint (ball (t:ℂ) ρ) K) :
    Ici (N29_3R.bv g x).re⊆(fun t : ℝ => (N29_3R.bv g t).re) '' Ici x := by
  intro y hy
  obtain ⟨B,hB⟩ := N29_3R.abs_bv_sub_le hK hg
  let t := max x (y+B+1)
  have ht : t∈Ici x := by change x ≤ max x (y+B+1); exact le_max_left _ _
  have hyt : y≤(N29_3R.bv g t).re := by
    have h := (abs_le.1 (hB t (hfree t ht))).1
    have h' := le_max_right x (y+B+1)
    dsimp [t] at h ⊢
    linarith
  have hc : ContinuousOn (fun t : ℝ => (N29_3R.bv g t).re) (Icc x t) := by
    intro z hz
    obtain ⟨ρ,hρ,hd⟩ := hfree z hz.1
    obtain ⟨b,hb,hb',h⟩ := N29_3R.hasDerivAt_bv hK hg hρ hd
    exact h.continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc ht hc ⟨hy,hyt⟩
  exact ⟨z,hz.1,he⟩

theorem free_left_ray_range {K : Set ℂ} {g : ℂ→ℂ} (hK : IsHPHull K)
    (hg : IsMapOut K g) {x : ℝ}
    (hfree : ∀ t∈Iic x,∃ ρ>0,Disjoint (ball (t:ℂ) ρ) K) :
    Iic (N29_3R.bv g x).re⊆(fun t : ℝ => (N29_3R.bv g t).re) '' Iic x := by
  intro y hy
  obtain ⟨B,hB⟩ := N29_3R.abs_bv_sub_le hK hg
  let t := min x (y-B-1)
  have ht : t∈Iic x := by change min x (y-B-1) ≤ x; exact min_le_left _ _
  have hyt : (N29_3R.bv g t).re≤y := by
    have h := (abs_le.1 (hB t (hfree t ht))).2
    have h' := min_le_right x (y-B-1)
    dsimp [t] at h ⊢
    linarith
  have hc : ContinuousOn (fun t : ℝ => (N29_3R.bv g t).re) (Icc t x) := by
    intro z hz
    obtain ⟨ρ,hρ,hd⟩ := hfree z hz.2
    obtain ⟨b,hb,hb',h⟩ := N29_3R.hasDerivAt_bv hK hg hρ hd
    exact h.continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc ht hc ⟨hyt,hy⟩
  exact ⟨z,hz.2,he⟩

/-- The driver of an interior tip lies strictly between the hydro
boundary coordinates of any two free rays on opposite sides of the slit. -/
theorem hydro_driver_before_free_right {K : Set ℂ} {g : ℂ→ℂ} {f : SphereMap} {cap : NNReal}
    (hK : IsHPHull K) (hg : IsMapOut K g) (hf : Hydro.IsHydro (H\K) cap f)
    {x w : ℝ} (hw : f (realPt w)∈half)
    (hfree : ∀ t∈Ici x,∃ ρ>0,Disjoint (ball (t:ℂ) ρ) K) :
    w<(N29_3R.bv g x).re := by
  by_contra h
  obtain ⟨t,ht,he⟩ := free_right_ray_range hK hg hfree (le_of_not_gt h)
  obtain ⟨ρ,hρ,hd⟩ := hfree t ht
  have h := hydro_free_access hK hg hf hρ hd
  change (N29_3R.bv g t).re=w at he
  rw [he] at h
  rw [h] at hw
  exact (N4_5B.realPt_mem_frontier t).2 hw

theorem hydro_driver_after_free_left {K : Set ℂ} {g : ℂ→ℂ} {f : SphereMap} {cap : NNReal}
    (hK : IsHPHull K) (hg : IsMapOut K g) (hf : Hydro.IsHydro (H\K) cap f)
    {x w : ℝ} (hw : f (realPt w)∈half)
    (hfree : ∀ t∈Iic x,∃ ρ>0,Disjoint (ball (t:ℂ) ρ) K) :
    (N29_3R.bv g x).re<w := by
  by_contra h
  obtain ⟨t,ht,he⟩ := free_left_ray_range hK hg hfree (le_of_not_gt h)
  obtain ⟨ρ,hρ,hd⟩ := hfree t ht
  have h := hydro_free_access hK hg hf hρ hd
  change (N29_3R.bv g t).re=w at he
  rw [he] at h
  rw [h] at hw
  exact (N4_5B.realPt_mem_frontier t).2 hw

end IGBlueprint.Lib.N59_2
