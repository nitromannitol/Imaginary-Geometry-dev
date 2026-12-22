import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N9_3_ComposeImage
import IGBlueprint.Lib.N9_3_ClosedBank
import IGBlueprint.Lib.N9_3_FullPocket

set_option autoImplicit false

/-! 9.3/46. The turned composite is a half-plane uniformization with the expected bank. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

theorem TurnDomain {f : SphereMap} {U : Region}
    (hf : StripChart f U (pt 0) pole) (hU : U ⊆ half) {p : Pass} (hp : p.good)
    {g : SphereMap} (hg : EqOn g (f ∘ p.retained.chart ∘ exchange) (closure half)) :
    (∃ V : Region, Extended g half V ∧ V ⊆ half) ∧
    g '' closure p.side.opp.physicalRay ⊆ (p.arc.map f).trace := by
  have hfp := FullPocket (s := p.side.opp) hp.2.1 hp.2.2.1 hp.2.2.2.1
  change StripChart p.retained.chart (onSphere p.retained.dom) (pt 0) pole ∧
    onSphere p.retained.dom ⊆ half ∧
    bank p.retained.chart p.side.opp = p.side.opp.physicalRay ∧
    bank p.retained.chart p.side.opp.opp = p.arc.openTrace at hfp
  obtain ⟨hq, hqd, _, hqo⟩ := hfp
  rw [Side.opp_opp] at hqo
  have hof : p.retained.ofChord p.arc := hp.2.2.2.2.1
  have hex : Extended exchange half half := by
    have hh : IsRegion half := hf.1.1.1.1
    have hbij : BijOn exchange half half :=
      ⟨fun _ hz => N17_2Raw.mapsTo_exchange_half hz,
        fun _ _ _ _ h => N7_1C.exchange_injective h,
        fun y hy => ⟨exchange y, N17_2Raw.mapsTo_exchange_half hy, N7_3Pocket.exchange_invol y⟩⟩
    refine ⟨⟨hh, hh, hbij, N17_2Rev.continuous_exchange.continuousOn, fun z hz _ => ?_⟩,
      N17_2Rev.continuous_exchange.continuousOn⟩
    have hzH : z ∈ QuantumZipper.H := N6_6.mem_of_pt_mem_half hz
    have hz0 : z ≠ 0 := by
      intro h; rw [h] at hzH; simp [QuantumZipper.H] at hzH
    have e : localCoord exchange =ᶠ[𝓝 z] fun w => -w⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      show value (exchange (pt w)) = -w⁻¹
      rw [N6_3.exchange_pt hw]
      rfl
    exact ((differentiableAt_id.inv hz0).neg).congr_of_eventuallyEq e
  have h1 := ComposeImage (f := p.retained.chart) (g := exchange) hq.1.1 hqd hex Subset.rfl
    (fun _ hz => N7_3Pocket.exchange_mem_closure_half hz)
  have hm : MapsTo (p.retained.chart ∘ exchange) (closure half) (closure half) :=
    fun _ hz => N7_3OnePass.pocket_maps hof (N7_3Pocket.exchange_mem_closure_half hz)
  have h2 := ComposeImage (f := f) (g := p.retained.chart ∘ exchange) hf.1.1 hU h1.1 h1.2 hm
  have hg' : EqOn g (f ∘ (p.retained.chart ∘ exchange)) (closure half) := hg
  refine ⟨⟨_, ?_, h2.2⟩, ?_⟩
  · have hE := h2.1
    have hsub : half ⊆ closure half := subset_closure
    refine ⟨⟨hE.1.1, hE.1.2.1, hE.1.2.2.1.congr (fun z hz => (hg' (hsub hz)).symm),
      hE.1.2.2.2.1.congr (fun z hz => hg' (hsub hz)), fun z hz hne => ?_⟩,
      hE.2.congr hg'⟩
    have hzH : z ∈ QuantumZipper.H := N6_6.mem_of_pt_mem_half hz
    have hval : ∀ w ∈ QuantumZipper.H,
        g (pt w) = (f ∘ (p.retained.chart ∘ exchange)) (pt w) :=
      fun w hw => hg' (hsub (mem_image_of_mem _ hw))
    have e : localCoord g =ᶠ[𝓝 z] localCoord (f ∘ (p.retained.chart ∘ exchange)) := by
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hzH] with w hw
      exact congrArg value (hval w hw)
    rw [hval z hzH] at hne
    exact (hE.1.2.2.2.2 z hz hne).congr_of_eventuallyEq e
  · rintro _ ⟨w, hw, rfl⟩
    have hsubray : ∀ t : Side, closure t.physicalRay ⊆ closure half := fun t =>
      closure_minimal (by rintro _ ⟨y, _, rfl⟩; exact N4_5J.realPt_mem_closure y)
        isClosed_closure
    have hwc := hsubray p.side.opp hw
    have hex_w : exchange w ∈ closure p.side.physicalRay := by
      have h3 := image_closure_subset_closure_image (s := p.side.opp.physicalRay)
        N17_2Rev.continuous_exchange (mem_image_of_mem _ hw)
      rwa [N7_3Pocket.exchange_physicalRay_eq_opp, Side.opp_opp] at h3
    have hcb := ClosedBank hq p.side (mem_image_of_mem p.retained.chart hex_w)
    rw [hqo] at hcb
    have hmem : p.retained.chart (exchange w) ∈ p.arc.trace := by
      rcases hcb with h | h | h
      · exact image_mono Ioo_subset_Icc_self h
      · rw [h]; exact ⟨0, by simp, hp.2.1.1⟩
      · rw [mem_singleton_iff.1 h]; exact ⟨1, by simp, hp.2.1.2.1⟩
    rw [hg' hwc, N7_3Base.curve_trace_map isClosed_closure.isCompact hf.1.1.2 hp.2.1.2.2]
    exact mem_image_of_mem f hmem

end IGBlueprint.Lib.N9_3
