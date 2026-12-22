import IGBlueprint.Lib.N27_1CollarRef

/-! 27.1: a first contact from a disjoint closed past. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefScale

theorem PreContact {a b : Passage} {T s t : ℝ} (ht : T ∈ a.I) (hs : s < T)
    (hi : a.isolatedIn (a.I ∩ Iic T) s) (hb : b.fresh t)
    (he : a.pos s = b.pos t) {C : Set ℂ}
    (hc : b.pos '' (b.I ∩ Iio t) ⊆ C) (hd : Disjoint C (a.earlier T)) :
    a.firstAt b T s t ∧ (∀ᶠ u in 𝓝[<] t, b.pos u ∉ a.earlier T) := by

  refine ⟨⟨ht, hs, hi, hb, he, hd.mono hc subset_closure⟩, ?_⟩
  obtain ⟨d, hd0, hsub, -⟩ := hb.1
  have h1 : Icc (t-d) (t+d) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with u hu hut
  exact Set.disjoint_left.1 hd (hc ⟨u, ⟨hsub hu, hut⟩, rfl⟩)

end IGBlueprint.Lib.N27_1
