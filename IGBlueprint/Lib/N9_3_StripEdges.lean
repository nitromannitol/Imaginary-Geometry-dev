import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N17_2Chart

set_option autoImplicit false

/-! 9.3/50. The closed image, frontier and inverse of a strip chart. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

theorem StripEdges {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole) :
    f '' closure half = closure U ∧
    frontier U = bank f .left ∪ bank f .right ∪ {pt 0,pole} ∧
    ContinuousOn (InverseOn f (closure half)) (closure U) ∧
    ∀ z ∈ closure half, InverseOn f (closure half) (f z) = z := by
  have hU : IsRegion U := hf.1.1.1.2.1
  have hb : BijOn f half U := hf.1.1.1.2.2.1
  have hc : ContinuousOn f (closure half) := hf.1.1.2
  have h0 : f (pt 0) = pt 0 := hf.1.2.1
  have hp : f pole = pole := hf.1.2.2
  have hinj : InjOn f (closure half) := hf.2
  have himg : f '' closure half = closure U := by
    refine subset_antisymm ?_ ?_
    · rw [← hb.image_eq]; exact hc.image_closure
    · rw [← hb.image_eq]
      exact closure_minimal (image_mono subset_closure)
        (isClosed_closure.isCompact.image_of_continuousOn hc).isClosed
  have hinv : ∀ z ∈ closure half, InverseOn f (closure half) (f z) = z := by
    intro z hz
    have h : ∃ x, x ∈ closure half ∧ f x = f z := ⟨z, hz, rfl⟩
    have h' := Classical.epsilon_spec h
    exact hinj h'.1 hz h'.2
  have hhalf0 : pt (0:ℂ) ∉ half := by
    intro h
    have h1 := N6_6.mem_of_pt_mem_half h
    simp [QuantumZipper.H] at h1
  have hhalfp : pole ∉ half := by
    rintro ⟨z, _, hz⟩; exact OnePoint.coe_ne_infty z hz
  have hreal : ∀ t : Side, ∀ q ∈ t.physicalRay, q ∈ closure half ∧ q ∉ half := by
    intro t q hq
    obtain ⟨x, _, rfl⟩ := hq
    refine ⟨N4_5J.realPt_mem_closure x, fun h => ?_⟩
    have h1 := N6_6.mem_of_pt_mem_half h
    simp [QuantumZipper.H] at h1
  have hbd : closure half \ half =
      Side.left.physicalRay ∪ Side.right.physicalRay ∪ {pt 0,pole} := by
    ext q
    constructor
    · rintro ⟨hq, hq'⟩
      rcases N7_3.closure_half_cases .left hq with h | h | ⟨z, hz, h⟩ | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact absurd (h ▸ mem_image_of_mem _ hz : q ∈ half) hq'
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    · rintro ((h | h) | h | h)
      · exact hreal _ q h
      · exact hreal _ q h
      · rw [h]; exact ⟨by simpa [realPt] using N4_5J.realPt_mem_closure 0, hhalf0⟩
      · rw [mem_singleton_iff.1 h]; exact ⟨N1_1.pole_mem_closure_half, hhalfp⟩
  have hfr : frontier U = f '' (closure half \ half) := by
    rw [hU.1.frontier_eq, ← himg, ← hb.image_eq]
    refine subset_antisymm ?_ ?_
    · rintro y ⟨⟨z, hz, rfl⟩, hy⟩
      exact ⟨z, ⟨hz, fun h => hy (mem_image_of_mem f h)⟩, rfl⟩
    · rintro _ ⟨z, ⟨hz, hzn⟩, rfl⟩
      refine ⟨mem_image_of_mem f hz, ?_⟩
      rintro ⟨w, hw, hwz⟩
      exact hzn (hinj (subset_closure hw) hz hwz ▸ hw)
  refine ⟨himg, ?_, ?_, hinv⟩
  · rw [hfr, hbd, image_union, image_union, image_pair, h0, hp]
    rfl
  · rw [← himg, continuousOn_iff_isClosed]
    intro t ht
    refine ⟨f '' (closure half ∩ t),
      ((isClosed_closure.inter ht).isCompact.image_of_continuousOn
        (hc.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨h1, z, hz, rfl⟩
      rw [mem_preimage, hinv z hz] at h1
      exact ⟨mem_image_of_mem f ⟨hz, h1⟩, mem_image_of_mem f hz⟩
    · rintro ⟨⟨z, ⟨hz, hzt⟩, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      rw [mem_preimage, hinv z hz]
      exact hzt

end IGBlueprint.Lib.N9_3
