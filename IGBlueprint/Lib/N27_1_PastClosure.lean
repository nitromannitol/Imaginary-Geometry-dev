import IGBlueprint.Lib.N27_1CollarRef

/-! 27.1: the closed past of a fresh time lies in the closure of its strict past. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefScale

theorem PastClosure {b : Passage} {t : ℝ} (hb : b.fresh t) {C : Set ℂ}
    (hc : b.pos '' (b.I ∩ Iio t) ⊆ C) :
    b.earlier t ⊆ closure C := by

  obtain ⟨d, hd0, hsub, hcont, -⟩ := hb.1
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨u, ⟨huI, hut⟩, rfl⟩
  rcases lt_or_eq_of_le (mem_Iic.1 hut) with h | h
  · exact subset_closure (hc ⟨u, ⟨huI, h⟩, rfl⟩)
  · rw [h]
    have h1 : Icc (t-d) (t+d) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
    have hca : ContinuousAt b.pos t := hcont.continuousAt h1
    refine mem_closure_of_tendsto (b := 𝓝[<] t) (hca.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with v hv hvt
    exact hc ⟨v, ⟨hsub hv, hvt⟩, rfl⟩

end IGBlueprint.Lib.N27_1
