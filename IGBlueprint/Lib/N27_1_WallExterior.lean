import IGBlueprint.Lib.N25_6ExteriorTail
import IGBlueprint.Lib.N21_3ExtLog

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6 N21_3

/-- A wall image which starts below the trace stays in the unbounded component (27.1, card 213). -/
theorem WallExterior {b : PlaneRay} {s : ℝ} {f : ℂ → ℂ} {y : ℝ}
    (hk : IsCompact (b.trace s)) (hh : ∀ z ∈ b.trace s, -1 < z.im)
    (hc : ContinuousOn f IGBlueprint.H)
    (hd : Disjoint (f '' IGBlueprint.H) (b.trace s))
    (ht : Tendsto f (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (-Complex.I))) :
    MapsTo f IGBlueprint.H (b.exterior s) := by
  have ha : ∃ a : ℝ, -1 < a ∧ ∀ z ∈ b.trace s, a < z.im := by
    rcases (b.trace s).eq_empty_or_nonempty with h | h
    · exact ⟨0, by norm_num, by simp [h]⟩
    · obtain ⟨m, hm, hmin⟩ := hk.exists_isMinOn h Complex.continuous_im.continuousOn
      obtain ⟨a, ha1, ha2⟩ := exists_between (hh m hm)
      exact ⟨a, ha1, fun z hz => lt_of_lt_of_le ha2 (hmin hz)⟩
  obtain ⟨a, ha1, ha2⟩ := ha
  have hHe : IGBlueprint.H = {z : ℂ | 0 < z.im} := rfl
  have hH : IsPreconnected IGBlueprint.H := by
    rw [hHe]; exact (convex_halfSpace_im_gt 0).isPreconnected
  have : (𝓝[IGBlueprint.H] (y : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [hHe, Complex.closure_setOfPred_lt_im]
    simp
  have hev : ∀ᶠ z in 𝓝[IGBlueprint.H] (y : ℂ), (f z).im < a :=
    ((Complex.continuous_im.tendsto _).comp ht).eventually
      (gt_mem_nhds (show (-Complex.I).im < a by simpa using ha1))
  obtain ⟨w, hw, hwH⟩ := (hev.and self_mem_nhdsWithin).exists
  have h := N25_6.exterior_of_connected_near_receiver (K := b.trace s) (S := f '' IGBlueprint.H)
    ha2 (hH.image f hc) hd (mem_image_of_mem f hwH) hw.le
  intro x hx
  exact h (mem_image_of_mem pt (mem_image_of_mem f hx))

end IGBlueprint.Lib.N27_1
