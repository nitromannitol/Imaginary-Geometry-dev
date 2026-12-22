import IGBlueprint.CommonGate

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem local_switch {a b : Passage} {s t x y : ℝ}
    (h : (x,y) ≠ (s,t)) {U V : Set ℝ} (hu : U ∈ 𝓝 s) (hv : V ∈ 𝓝 t)
    (hn : ∀ p ∈ a.crossPairs b, p.1 ∈ U → p.2 ∈ V → p = (x,y)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ a.crossPairs b, δ ≤ dist p (s,t) := by
  have h1 : U ×ˢ V ∩ {(x,y)}ᶜ ∈ 𝓝 (s,t) :=
    inter_mem (prod_mem_nhds hu hv) (isClosed_singleton.isOpen_compl.mem_nhds h.symm)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨δ, hδ, fun p hp => le_of_not_gt fun hd => ?_⟩
  have := hb (Metric.mem_ball.2 hd)
  exact this.2 (hn p hp this.1.1 this.1.2)
