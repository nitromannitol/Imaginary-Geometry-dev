import IGBlueprint.Lib.N27_1_ReadFinalCore
import IGBlueprint.Lib.N27_1_ExitRegProper
import IGBlueprint.Lib.N27_1_ExitRegPlane

/-! # Node 27.1, piece 9.02 (`readFinal`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items

/-- The regularity of every exit, under both exit laws. -/
theorem exitReg_onExits {k : ℝ} (hk : flowing k) :
    onExits k fun U _ J τ => ∀ᵐ x ∂J, ExitReg U x.1 (τ x.1) :=
  ⟨fun _ _ _ _ _ hu hv hj ht => exitRegProper hk hu hv hj ht,
    fun _ _ _ hv hs hp ht => exitRegPlane hk hv hs hp ht⟩

theorem readFinal {k : ℝ} (hk : flowing k) (seven : I7 k) (eight : I8 k) :
    onExits k fun U m J τ =>
      ∃ M : ExitPair U → Fld U, ∀ᵐ x ∂J,
        actualMean k m τ x (M x) ∧ ReadsFinal k U (oldObs τ x) (M x) :=
  readFinal_of_reg hk (exitReg_onExits hk) seven eight

end Items

end IGBlueprint.Lib.N27_1.Q025
