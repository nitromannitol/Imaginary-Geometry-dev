import IGBlueprint.Lib.N27_4_ExtendPair
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N30_1AffineDiskEmbedding

/-!
# Node 27.4: pullback of a flattening through a chart

Near a point of the half plane the composition of a chart with a flattening is again the restriction of
a flattening, and its pair angle is the sum of the two pair angles.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE


theorem pull_flat {p : ℂ} (hp : p ∈ H) {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ}
    (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hl : PairLift H f L)
    {F : Flattening} (hF : PairLift univ F.F F.L) :
    ∃ G : Flattening, PairLift univ G.F G.L ∧
      ∃ U ∈ 𝓝 p, EqOn G.F (F.F ∘ f) U ∧
        ∀ z ∈ U, ∀ w ∈ U, z ≠ w → G.L z w = L z w + F.L (f z) (f w) := by
  have ho : IsOpen H := QuantumZipper.isOpen_H
  obtain ⟨r, hr, hC⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hp)
  have hB : Metric.ball p r ⊆ H := Metric.ball_subset_closedBall.trans hC
  obtain ⟨W, hW⟩ := N30_1AffineDiskEmbedding.exists_homeo_extending_ball hr
    (hd.continuousOn.mono hC) (hi.mono hC)
    (QuantumZipper.CA.isOpen_image_of_injOn' Metric.isOpen_ball (hd.mono hB) (hi.mono hB))
  let V : ℂ ≃ₜ ℂ := W.trans F.F
  have hV : ∀ z ∈ Metric.closedBall p r, V z = F.F (f z) := fun z hz => congrArg (fun x => F.F x) (hW hz)
  have hM : PairLift (Metric.closedBall p r) V (fun z w => L z w + F.L (f z) (f w)) := by
    refine ⟨?_, fun z hz w hw hne => ⟨?_, ?_⟩⟩
    · have k1 : ContinuousOn (Function.uncurry L)
          {z : ℂ × ℂ | z.1 ∈ Metric.closedBall p r ∧ z.2 ∈ Metric.closedBall p r ∧ z.1 ≠ z.2} :=
        hl.1.mono fun z hz => ⟨hC hz.1, hC hz.2.1, hz.2.2⟩
      have k2 : ContinuousOn (fun z : ℂ × ℂ => (f z.1, f z.2))
          {z : ℂ × ℂ | z.1 ∈ Metric.closedBall p r ∧ z.2 ∈ Metric.closedBall p r ∧ z.1 ≠ z.2} :=
        (hd.continuousOn.comp continuousOn_fst fun z hz => hC hz.1).prodMk
          (hd.continuousOn.comp continuousOn_snd fun z hz => hC hz.2.1)
      exact k1.add (hF.1.comp k2 fun z hz =>
        ⟨mem_univ _, mem_univ _, hi.ne (hC hz.1) (hC hz.2.1) hz.2.2⟩)
    · rw [hV z hz, hV w hw]
      exact N27_2.pair_comp hl hi hF (hC hw) (hC hz) hne.symm
    · show L z w + F.L (f z) (f w) = L w z + F.L (f w) (f z)
      rw [(hl.2 z (hC hz) w (hC hw) hne).2,
        (hF.2 (f z) (mem_univ _) (f w) (mem_univ _) (hi.ne (hC hz) (hC hw) hne)).2]
  obtain ⟨J, hJ, hJe⟩ := extend_pair hr hM
  exact ⟨⟨V, J⟩, hJ, Metric.closedBall p r, Metric.closedBall_mem_nhds p hr, hV, hJe⟩

end IGBlueprint.Lib.N27_4
