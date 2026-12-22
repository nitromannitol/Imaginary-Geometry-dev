import IGBlueprint.Lib.N27_1_DiscFiber

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- A one-preimage boundary point gives a limit of the inverse uniformization (27.1, card 237). -/
theorem InverseLimit {F : SphereMap} {U : Set Sph} (hf : Extended F half U)
    {x : Sph} (hx : x ∈ closure half) (hu : soleFiber F half (F x))
    {α : Type} {l : Filter α} {v : α → Sph} (hv : Tendsto v l (𝓝 (F x)))
    (he : ∀ᶠ t in l, v t ∈ U) :
    Tendsto (fun t => Function.invFunOn F half (v t)) l (𝓝[half] x) := by
  have hbij := hf.1.2.2.1
  have hw : ∀ᶠ t in l, Function.invFunOn F half (v t) ∈ half ∧
      F (Function.invFunOn F half (v t)) = v t := by
    filter_upwards [he] with t ht
    exact ⟨Function.invFunOn_mem (hbij.surjOn ht), Function.invFunOn_eq (hbij.surjOn ht)⟩
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hw.mono fun t h => h.1⟩
  refine tendsto_nhds.2 fun V hV hxV => ?_
  have hC : IsCompact (closure half \ V) := isClosed_closure.isCompact.diff hV
  have hFC : IsClosed (F '' (closure half \ V)) :=
    (hC.image_of_continuousOn (hf.2.mono sdiff_subset)).isClosed
  have hxC : F x ∉ F '' (closure half \ V) := by
    rintro ⟨y, hy, hFy⟩
    have h := hu y hy.1 x hx hFy rfl
    exact hy.2 (h ▸ hxV)
  filter_upwards [hv.eventually (hFC.isOpen_compl.mem_nhds hxC), hw] with t ht h
  by_contra hV'
  exact ht ⟨_, ⟨subset_closure h.1, hV'⟩, h.2⟩

end IGBlueprint.Lib.N27_1
