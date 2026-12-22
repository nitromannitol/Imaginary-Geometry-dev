import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4StageRestart
import IGBlueprint.Lib.N27_4StageLanding
import QuantumZipper.Proofs.Loewner.CaraRZ

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4LandingBank IGBlueprint.N27_4CapBoundary
open QuantumZipper (fwdHull fwdMapInv Hbar)
open QuantumZipper.RS (shiftDrive)
local notation "ZH" => QuantumZipper.H

theorem short_tail {W : ℝ → ℝ} {η : ℝ → ℂ}
    (hg : IsLoewnerTrace W η) (hc : Continuous W) (hz : W 0 = 0)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) :
    ∃ L ∈ Ioo 0 T, ∀ R ∈ Icc L T,
      fwdHull (shiftDrive W R) (T - R) ⊆ closedBall 0 d ∧
      ∀ u ∈ Icc 0 (T - R), ∀ ξ ∈ Hbar,
        ‖extendFrom ZH (fwdMapInv (shiftDrive W R) u) ξ - ξ‖ ≤ d := by
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc (d / 100) (by positivity)
  have hmin : 0 < min δ ((d / 100) ^ 2) := lt_min hδ (by positivity)
  have hm : max 0 (T - min δ ((d / 100) ^ 2)) < T := max_lt hT (by linarith)
  obtain ⟨L, hL1, hL2⟩ := exists_between hm
  have hL0 : 0 < L := lt_of_le_of_lt (le_max_left _ _) hL1
  refine ⟨L, ⟨hL0, hL2⟩, fun R hR => ?_⟩
  have hR0 : 0 ≤ R := hL0.le.trans hR.1
  have hTR : 0 ≤ T - R := sub_nonneg.2 hR.2
  have hsmall : T - R < min δ ((d / 100) ^ 2) := by
    have h1 := lt_of_le_of_lt (le_max_right (0:ℝ) _) hL1
    linarith [hR.1]
  have hbound : ∀ s ∈ Icc 0 (T - R), |shiftDrive W R s| ≤ d / 100 := by
    intro s hs
    have h1 : R ∈ Icc (0:ℝ) T := ⟨hR0, hR.2⟩
    have h2 : R + s ∈ Icc (0:ℝ) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h3 : dist (R + s) R < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 (lt_of_lt_of_le hsmall (min_le_left _ _))
    have h4 := hδc _ h2 _ h1 h3
    rw [Real.dist_eq] at h4
    exact h4.le
  have hsqrt : Real.sqrt (T - R) ≤ d / 100 := by
    calc Real.sqrt (T - R) ≤ Real.sqrt ((d / 100) ^ 2) :=
          Real.sqrt_le_sqrt (hsmall.le.trans (min_le_right _ _))
      _ = d / 100 := Real.sqrt_sq (by positivity)
  have hJ := QuantumZipper.RS.continuous_shiftDrive hc R
  have hJ0 := QuantumZipper.RS.shiftDrive_zero W R
  refine ⟨?_, fun u hu ξ hξ => ?_⟩
  · rcases hTR.eq_or_lt with h | h
    · rw [← h, QuantumZipper.RS.fwdHull_zero_eq_empty hJ]
      exact empty_subset _
    · refine (QuantumZipper.CaraR.fwdHull_subset_closedBall hJ h hbound).trans
        (closedBall_subset_closedBall ?_)
      linarith
  · have hγ := hg.isLoewnerTrace_shift hc hz hR0
    have h1 := WangWu.norm_extendFrom_sub_le hγ hJ hJ0 hu.1 (M := d / 100)
      (fun r hr => hbound r (Icc_subset_Icc_right hu.2 hr)) hξ
    have hsu : Real.sqrt u ≤ d / 100 := (Real.sqrt_le_sqrt hu.2).trans hsqrt
    linarith

end IGBlueprint.Lib.N27_4
