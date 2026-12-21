import IGBlueprint.S02Path
import IGBlueprint.Lib.N5_4

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N5_4

open IGBlueprint

/-- The actual measurable first landing of a one-mark reference chord has
positive probability in every nonempty open interval beyond the mark. -/
theorem reference_landing_positive {k r x : ℝ} (hk : 0 < k) (hx : 0 < x)
    (hr : r ∈ Ioo (crit k) (avoid k)) {J : Set ℝ}
    (hJ : IsOpen J) (hJn : J.Nonempty) (hJx : J ⊆ Ioi x) :
    0 < (stageLaw k (.one .right x r)) {a | N2_4Land.landM x hx a ∈ J} := by
  let μ := stageLaw k (.one .right x r)
  have hG : ∀ᵐ a ∂μ, a ∈ N2_4Swallow.goodSet x hx := by
    obtain ⟨e,X,hR,-,hmap⟩ : IsStageLaw k (.one .right x r) μ :=
      Classical.epsilon_spec (StageLaw.exists_isStageLaw hk (N2_4.ordered_one hx.le))
    rw [← hmap]
    exact (ae_map_iff (p := fun a : Stage => a ∈ N2_4Swallow.goodSet x hx) hR.1.aemeasurable
      (N2_4Swallow.measurableSet_goodSet x hx)).2 (N2_4Swallow.ae_mem_of_runs hk hx hr.2 hR)
  have he : landing .right 0 =ᵐ[μ] N2_4Land.landM x hx :=
    hG.mono fun a ha => N2_4Land.land_eq_landM hx ha
  obtain ⟨_,f,hfm,hf,hLaw⟩ := (n2_4 k r x hk hx).2.2.2 hr.1 hr.2
  have hLaw' : μ.map (N2_4Land.landM x hx) = weight (volume.restrict (Ioi x)) f :=
    (Measure.map_congr he).symm.trans hLaw
  have hMeas := N2_4Land.measurable_landM x hx
  change 0 < μ ((N2_4Land.landM x hx) ⁻¹' J)
  rw [← Measure.map_apply hMeas hJ.measurableSet,hLaw',weight,
    withDensity_apply _ hJ.measurableSet,Measure.restrict_restrict hJ.measurableSet,
    inter_eq_left.2 hJx]
  by_contra hn
  push_neg at hn
  have hz := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hfm)).1 (le_antisymm hn bot_le)
  have hzero : volume J = 0 := by
    have ha : ∀ᵐ y ∂volume.restrict J, False := by
      filter_upwards [hz,ae_restrict_mem hJ.measurableSet] with y hy hyJ
      exact (ENNReal.ofReal_pos.2 (hf y (hJx hyJ))).ne' hy
    simpa using ae_iff.1 ha
  exact (hJ.measure_pos volume hJn).ne' hzero

end IGBlueprint.Lib.N5_4
