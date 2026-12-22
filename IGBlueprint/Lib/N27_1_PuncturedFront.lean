import IGBlueprint.Lib.N27_1_FirstClear
import IGBlueprint.Lib.N27_1_KeepFoot

/-! Node 27.1, card 225: the front without its end is connected. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric

theorem PuncturedFront {a : PlaneRay} {s T : ℝ} (hs : s < T)
    (hc : Continuous a.η) (h0 : Tendsto a.η atBot (𝓝 0)) (ht : clearTail a s T) :
    IsConnected (frontAt a s \ {above a s}) := by
  have hca : Continuous (above a) := hc.add continuous_const
  have hsT := ht s ⟨le_rfl, hs.le⟩
  have hV : IsConnected (above a '' Iio s) :=
    ⟨nonempty_Iio.image _, isPreconnected_Iio.image _ hca.continuousOn⟩
  have hlim : Tendsto (above a) atBot (𝓝 Complex.I) := by
    have h := h0.add_const Complex.I
    rw [zero_add] at h
    exact h
  have hI : Complex.I ∈ closure (above a '' Iio s) :=
    mem_closure_of_tendsto hlim ((eventually_lt_atBot s).mono fun t h => mem_image_of_mem _ h)
  have hW : IsConnected (insert Complex.I (above a '' Iio s)) :=
    hV.subset_closure (subset_insert _ _) (insert_subset hI subset_closure)
  have he : insert Complex.I (above a '' Iio s) = frontAt a s \ {above a s} := by
    ext z
    constructor
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · refine ⟨⟨0, Or.inl rfl, zero_add _⟩, fun h => hsT.1 ?_⟩
        have h' : (0:ℂ) + Complex.I = a.η s + Complex.I := by rw [zero_add]; exact h
        exact (add_right_cancel h').symm
      · exact ⟨⟨a.η v, Or.inr ⟨v, mem_Iic.2 (le_of_lt hv), rfl⟩, rfl⟩,
          fun h => hsT.2 v hv (add_right_cancel h)⟩
    · rintro ⟨⟨w, hw, rfl⟩, hn⟩
      rcases hw with hw | ⟨v, hv, rfl⟩
      · rw [hw]
        exact Or.inl (zero_add _)
      · have hvs : v ≠ s := fun h => hn (by rw [h]; rfl)
        exact Or.inr ⟨v, mem_Iio.2 (lt_of_le_of_ne (mem_Iic.1 hv) hvs), rfl⟩
  exact he ▸ hW

end IGBlueprint.Lib.N27_1
