import IGBlueprint.Lib.S2_N11_4FrameSplit
import IGBlueprint.Lib.N6_3FinNull

/-!
# Node 11.4: the shields of the pair from those of the alternative chord

The shield of the chord's partition is the image of the shield of the alternative one under the
change of charts. It is enough to know that the curves in question are drawn in the alternative chart
too, and have one preimage point by point in the chart of the chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R

theorem trace_map_on {f : SphereMap} {c : Curve} (hf : ContinuousOn f c.trace) :
    (c.map f).trace = f '' c.trace := by
  have h1 : ContinuousOn (f ∘ c.run) unitInterval :=
    hf.comp (N1_2.continuousOn_run c) fun s hs => ⟨s, hs, rfl⟩
  have h2 : (c.map f).trace = (Curve.ofFun (f ∘ c.run)).trace := rfl
  rw [h2, N5_2.trace_ofFun h1, image_comp]
  rfl

/-- **The shields of the pair.** `use` is the family of curves in the sphere. -/
theorem shieldsAll_pair {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n} {φ : SphereMap}
    (hQ : Partition.validW Q N B δ) (hQg : Q.d.good) (hc : Changes d Q φ) {use : Curve → Prop}
    (halt : ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
      use (c.map Q.d.f) → c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded)
    (hlift : ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half → use (c.map d.f) →
      ∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
        c'.map Q.d.f = c.map d.f ∧ d.f '' c.trace ⊆ Q.d.f '' c'.trace)
    (huniq : ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half → use (c.map d.f) →
      ∀ u ∈ c.trace, ∀ v ∈ closure half, d.f v = d.f u → v = u) :
    (pair d Q φ).shieldsAll use := by
  intro t
  cases t
  swap
  · exact halt
  intro _ c hs h0 hcl hu
  change c.trace ⊆ closure (pull d Q φ).common ∧ Disjoint c.trace (pull d Q φ).excluded
  change use (c.map d.f) at hu
  obtain ⟨c', hs', h0', hcl', he, himg⟩ := hlift c hs h0 hcl hu
  obtain ⟨hin, hdis⟩ := halt c' hs' h0' hcl' (he ▸ hu)
  have hfit : closure Q.common ⊆ fitDom Q := subset_union_left
  have hlie : ∀ u ∈ c.trace, ∃ v ∈ c'.trace, φ v = u := by
    intro u hu'
    obtain ⟨v, hv, e⟩ := himg (mem_image_of_mem _ hu')
    have hvf : v ∈ fitDom Q := hfit (hin hv)
    exact ⟨v, hv, huniq c hs h0 hcl hu u hu' _ (hc.maps hvf) ((hc.agree hvf).trans e)⟩
  constructor
  · intro u hu'
    obtain ⟨v, hv, rfl⟩ := hlie u hu'
    rw [pull_common]
    exact (((hc.cont.mono hfit) v (hin hv)).mono subset_closure).mem_closure_image (hin hv)
  · rw [Set.disjoint_left]
    intro u hu' hex
    obtain ⟨v, hv, rfl⟩ := hlie u hu'
    obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 hex
    change φ (Q.gate i w) = φ v at e
    have hg : Q.gate i w ∈ fitDom Q := Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hw⟩)
    have hgv : Q.gate i w = v := hc.inj hg (hfit (hin hv)) e
    exact Set.disjoint_left.1 hdis hv (mem_iUnion.2 ⟨i, w, hw, hgv⟩)

end Lib.N11_4F
end IGBlueprint
