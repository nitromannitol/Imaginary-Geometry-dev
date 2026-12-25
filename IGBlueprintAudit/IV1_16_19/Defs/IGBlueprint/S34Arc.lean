import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S21Entrance
import Mathlib.Topology.EMetricSpace.BoundedVariation
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Radial
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.DiskMean
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.OpenMapping

/-! Copies from `IGBlueprint/S34Arc.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def separatorODE (I : Set ℝ) (w v : ℝ → ℝ) :=
  ContinuousOn w I ∧ ContinuousOn v I ∧
  ∀ t ∈ I, w t - v t ∈ Icc 0 fullTurn ∧
    (w t - v t ∈ Ioo 0 fullTurn →
      HasDerivWithinAt v (-Real.cot ((w t - v t)/2)) I t)

end IGBlueprint

end

end
