import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.N4_6Transfer

/-!
# Node 27.4: the integrated path equation under the coupled law

Under the coupled law of an ordered word the driver of the stage solves the integrated equation for some
Brownian path. The same holds for every realization of this law on the field space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open Sec2.Assembly Exist.Param12

theorem ae_isIntegratedSLEPath_coupled {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) :
    ∀ᵐ p ∂coupled k w, ∃ B_bm : ℝ≥0 → ℝ,
      IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR p.1.W
        (fun i => p.1.toDrive.left w i) (fun j => p.1.toDrive.right w j) B_bm p.1.life := by
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk hw
  let πc : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  haveI : IsProbabilityMeasure πc := by unfold πc; infer_instance
  let P := liftμ.{0} πc
  let Ω := ULift.{0} (XCode w.left.length w.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  haveI : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let A := N2_3KK.stageOfC w (fun t (p : Ω) => Wl t p.1) (fun i t (p : Ω) => cvL p.1.down i t)
    (fun j t (p : Ω) => cvR p.1.down j t) (fun p : Ω => cζ p.1.down)
  have hC := N2_3KK.isOptionalHullCoupling_canon hk hπ
  have hGood := N4_6RestartGen.ae_good_stageOfC hk hC
  have hA (ω : Ω) : A ω = (N4_6.canonPair w (ω.1.down, ω.2)).1 := by
    unfold A N4_6.canonPair N2_3KK.stageOfC N2_3KK.stageN
    congr 1
  have hLift : ∀ᵐ ω ∂P, ∃ B_bm : ℝ≥0 → ℝ,
      IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (A ω).W
        (fun i => (A ω).toDrive.left w i) (fun j => (A ω).toDrive.right w j) B_bm (A ω).life := by
    filter_upwards [hGood] with ω hω
    exact ⟨_, hω.2.1⟩
  refine N4_6.ae_coupled_of_canon hk hw hπ ?_
  simp only [hA] at hLift
  unfold P at hLift
  rw [Exist.Param12.liftμ, Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hLift
  exact hLift

theorem ae_isIntegratedSLEPath_of_hasLaw {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered)
    {P : Measure HField} [IsProbabilityMeasure P] {S : HField → Stage}
    (hS : HasLaw (fun h => (S h, h)) (coupled k w) P) :
    ∀ᵐ h ∂P, ∃ B_bm : ℝ≥0 → ℝ,
      IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (S h).W
        (fun i => (S h).toDrive.left w i) (fun j => (S h).toDrive.right w j) B_bm (S h).life := by
  have hcoup := ae_isIntegratedSLEPath_coupled hk hw
  rw [← hS.2] at hcoup
  exact ae_of_ae_map hS.1 hcoup

end IGBlueprint.Lib.N27_4
