import IGBlueprint.CommonGate

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

/-- A chart carrying of one passage is carrying of every local reparametrization of it. -/
theorem reclock {C : GateChart} {k s t u : ℝ} {a b v : Passage}
    (hc : C.carries k b t v u) {I : Set ℝ} (hn : I ∈ 𝓝 s) (hi : I ⊆ a.I)
    {f : ℝ → ℝ} (hf : f s = t) (hm : StrictMonoOn f I) (hf' : ContinuousOn f I)
    (hp : ∀ x ∈ I, b.pos (f x) = a.pos x)
    (he : ∀ x ∈ I, ∀ y ∈ I, x < y →
      a.offset + chi k * a.arg x y = b.offset + chi k * b.arg (f x) (f y)) :
    C.carries k a s v u := by
  obtain ⟨hga, J, hJ, -, g, hg, hgJ, hgm, hgc, hcap, hoff⟩ := hc
  have hfs : ContinuousAt f s := hf'.continuousAt hn
  have hJ' : f ⁻¹' J ∈ 𝓝 s := hfs.preimage_mem_nhds (by rwa [hf])
  refine ⟨hga, I ∩ f ⁻¹' J, inter_mem hn hJ', inter_subset_left.trans hi, g ∘ f, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · show g (f s) = u
    rw [hf, hg]
  · exact fun x hx => hgJ hx.2
  · exact fun x hx y hy hxy => hgm hx.2 hy.2 (hm hx.1 hy.1 hxy)
  · exact hgc.comp (hf'.mono inter_subset_left) fun x hx => hx.2
  · intro x hx
    obtain ⟨h1, h2⟩ := hcap (f x) hx.2
    exact ⟨h1, h2.trans (hp x hx.1)⟩
  · intro x hx y hy hxy
    exact (he x hx.1 y hy.1 hxy).trans (hoff (f x) hx.2 (f y) hy.2 (hm hx.1 hy.1 hxy))

end IGBlueprint.Lib.N27_5
