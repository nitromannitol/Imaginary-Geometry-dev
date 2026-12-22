import IGBlueprint.Lib.N27_4_CoupledExclude
import IGBlueprint.Lib.N27_4_CutRestart
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N4_6Transfer

/-! The boundary point selected from the past is not hit later, for any random stage with the law of
one force point at the root (Node 27.4, card 101). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK
open InteractingSLE.LocalExt InteractingSLE.Sec2.Assembly InteractingSLE.Exist.Param12

private theorem stage_exclude_canon {k m : ℝ} (hk : flowing k) (hm : -2 < m) (s : Side)
    {sq : ℝ≥0} (hsq : 0 < sq) (hw : (Word.one s 0 m).ordered)
    {π : Measure (XCode (Word.one s 0 m).left.length (Word.one s 0 m).right.length ×
      LQGMetric.DistOn upperHalfPlaneOpens)}
    [IsProbabilityMeasure π] (hπ : CanonCond k (wdOf (Word.one s 0 m)) π)
    {Ξ : Type} [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {Q : Ξ → Stage}
    (hq : HasLawOn ν Q (stageLaw k (Word.one s 0 m)))
    (hcont : ∀ᵐ x ∂ν, Continuous (Q x).η) {E : Set Ξ} (he : MeasurableSet E)
    {z : Ξ → ℝ} (hz : Measurable z) (hc : ∀ a ∈ E, ∀ b ∈ E,
      (Q a).segment sq = (Q b).segment sq → z a = z b) :
    ∀ᵐ a ∂ν, a ∈ E → Function.Injective (Q a).η →
      ∀ tv : ℝ≥0, sq < tv → (Q a).η tv ≠ (z a : ℂ) := by
  haveI : StandardBorelSpace (ULift.{0} (XCode (Word.one s 0 m).left.length
    (Word.one s 0 m).right.length) × LQGMetric.DistOn upperHalfPlaneOpens) := standardBorel_lift _ _
  haveI : IsProbabilityMeasure (liftμ.{0} π) := by unfold liftμ; infer_instance
  have hC := isOptionalHullCoupling_canon hk.1 hπ
  have h1 := congrArg (Measure.map Prod.fst) (N2_3.isCoupledLaw_unique hk.1 hw
    (isCoupledLaw_of_coupling hk.1 hw hC) (N4_1.coupled_spec hk.1 hw))
  rw [Measure.map_map measurable_fst ((N4_6.measurable_stageOfC hC).prodMk measurable_snd),
    N15_6.coupled_fst hk.1 hw] at h1
  exact coupled_exclude hk hm s hC
    (InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1) hsq h1
    hq hcont he hz hc

theorem stage_exclude {k m : ℝ} (hk : flowing k) (hm : -2 < m) (s : Side)
    {sq : ℝ≥0} (hsq : 0 < sq)
    {Ξ : Type} [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {Q : Ξ → Stage}
    (hq : HasLawOn ν Q (stageLaw k (Word.one s 0 m)))
    (hcont : ∀ᵐ x ∂ν, Continuous (Q x).η) {E : Set Ξ} (he : MeasurableSet E)
    {z : Ξ → ℝ} (hz : Measurable z) (hc : ∀ a ∈ E, ∀ b ∈ E,
      (Q a).segment sq = (Q b).segment sq → z a = z b) :
    ∀ᵐ a ∂ν, a ∈ E → Function.Injective (Q a).η →
      ∀ tv : ℝ≥0, sq < tv → (Q a).η tv ≠ (z a : ℂ) := by
  have hw : (Word.one s 0 m).ordered := (word_one_ordered_iff s 0 m).2 (by simp)
  obtain ⟨π, hπ⟩ := exists_canonCond (ρL := (Word.one s 0 m).ρL) (ρR := (Word.one s 0 m).ρR) hk.1 hw
  exact stage_exclude_canon hk hm s hsq hw hπ hq hcont he hz hc

end IGBlueprint.Lib.N27_4
