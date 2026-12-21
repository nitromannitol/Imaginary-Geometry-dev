import IGBlueprint.CommonGate

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A comparison chart carries the original traversal whenever its local
increasing clock correspondence preserves positions and weighted secants. -/
theorem carries_of_local_reparam {C : GateChart} {k s t u : ℝ}
    {a b v : Passage} {J : Set ℝ} {R : ℝ → ℝ}
    (hJ : J ∈ 𝓝 s) (hJa : J ⊆ a.I) (hRs : R s = t)
    (hRm : StrictMonoOn R J) (hRc : ContinuousOn R J)
    (hpos : ∀ r ∈ J, b.pos (R r) = a.pos r)
    (harg : ∀ r ∈ J, ∀ w ∈ J, r < w →
      a.offset + chi k * a.arg r w = b.offset + chi k * b.arg (R r) (R w))
    (hc : C.carries k b t v u) : C.carries k a s v u := by
  obtain ⟨hv,I,hI,hIb,S,hSt,hSv,hSm,hSc,hpoint,hangle⟩ := hc
  have hsJ : s ∈ J := mem_of_mem_nhds hJ
  have hRt : Tendsto R (𝓝 s) (𝓝 t) := by
    rw [← hRs]
    exact (hRc s hsJ).continuousAt hJ
  let K := J ∩ R ⁻¹' I
  have hK : K ∈ 𝓝 s := inter_mem hJ (hRt hI)
  have hKJ : K ⊆ J := inter_subset_left
  have hKR : MapsTo R K I := fun _ hx => hx.2
  refine ⟨hv,K,hK,hKJ.trans hJa,S ∘ R,?_,hSv.comp hKR,?_,?_,?_,?_⟩
  · simpa only [Function.comp_apply,hRs] using hSt
  · exact hSm.comp (hRm.mono hKJ) hKR
  · exact hSc.comp (hRc.mono hKJ) hKR
  · intro r hr
    obtain ⟨hcap,he⟩ := hpoint (R r) (hKR hr)
    exact ⟨hcap,he.trans (hpos r (hKJ hr))⟩
  · intro r hr w hw hrw
    exact (harg r (hKJ hr) w (hKJ hw) hrw).trans
      (hangle (R r) (hKR hr) (R w) (hKR hw) (hRm (hKJ hr) (hKJ hw) hrw))

/-- The same canonical gate completion realizes the original pair once
both directed local clocks have been identified with the helper clocks. -/
theorem realizedPair_of_local_reparam {k s t u v : ℝ} {T : GatePair → Set HField}
    {O : Window} {h : Fld O} {a b A B : Passage}
    (ha : ∀ C w x, C.carries k A u w x → C.carries k a s w x)
    (hb : ∀ C w x, C.carries k B v w x → C.carries k b t w x)
    (hr : RealizedPair k T h A B u v) : RealizedPair k T h a b s t := by
  obtain ⟨g,H,C,hg,hT,hC,hfield,⟨x,hx⟩,⟨y,hy⟩⟩ := hr
  exact ⟨g,H,C,hg,hT,hC,hfield,⟨x,ha C _ x hx⟩,⟨y,hb C _ y hy⟩⟩

end IGBlueprint.Lib.N28_2
