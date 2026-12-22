import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N3_2FreeLaw
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N10_1Tail

set_option autoImplicit false

/-! 9.3/60. The exposed walks of a middle curve are safe. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base

theorem DrawSupport {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (ho : p.one = none)
    {M : Curve} (hm : p.isMiddle M) :
    Middle M ∧ IsProbabilityMeasure (p.sideKernel k .left M) ∧
    IsProbabilityMeasure (p.sideKernel k .right M) ∧
    ∀ᵐ W ∂p.K k M, SafeWalks .left M W.1 ∧ SafeWalks .right M W.2 := by
  have hc : halfChord M := hm.1
  have hs : M.Simple := hm.2.1
  have hmid : Middle M := by
    refine ⟨hc, hs, ?_⟩
    rintro q ⟨t, ht, rfl⟩
    have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
    have htr : M.run t ∈ M.trace := ⟨t, htI, rfl⟩
    have h0 : M.run t ≠ pt 0 := by
      intro h
      have h2 := hs htI ⟨le_rfl, zero_le_one⟩ (h.trans hc.1.symm)
      linarith [ht.1]
    have h1 : M.run t ≠ pole := by
      intro h
      have h2 := hs htI ⟨zero_le_one, le_rfl⟩ (h.trans hc.2.1.symm)
      linarith [ht.2]
    have hray : ∀ s : Side, M.run t ∉ s.physicalRay := fun s h =>
      Set.disjoint_left.1 (hm.2.2.2 s (Or.inl ho)) htr h
    rcases N7_3.closure_half_cases .left (hc.2.2 htr) with h | h | ⟨z, hz, h⟩ | h | h
    · exact absurd h h1
    · exact absurd h h0
    · exact h ▸ ⟨z, hz, rfl⟩
    · exact absurd h (hray _)
    · exact absurd h (hray _)
  have hside : ∀ s : Side, IsProbabilityMeasure (p.sideKernel k s M) ∧
      ∀ᵐ W ∂p.sideKernel k s M, SafeWalks s M W := by
    intro s
    have h73 := N7_3.n7_3_strict k s (p.wall s) hk (hp.1 s)
    dsimp only at h73
    have h := h73.2.2.2.2.2 M hmid
    have e : p.sideKernel k s M = bufferedWalks k s (p.wall s) M := if_pos (Or.inl ho)
    rw [e]
    exact h
  haveI := (hside .left).1
  haveI := (hside .right).1
  refine ⟨hmid, (hside .left).1, (hside .right).1, ?_⟩
  have h1 : ∀ᵐ W ∂p.K k M, SafeWalks .left M W.1 :=
    Measure.quasiMeasurePreserving_fst.ae (hside .left).2
  have h2 : ∀ᵐ W ∂p.K k M, SafeWalks .right M W.2 :=
    Measure.quasiMeasurePreserving_snd.ae (hside .right).2
  exact h1.and h2

end IGBlueprint.Lib.N9_3
