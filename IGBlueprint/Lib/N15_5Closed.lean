import IGBlueprint.Lib.N15_5Fin
import IGBlueprint.Lib.N3_2Closed

/-! # Node 15.5, with node 3.2 and Yu's Proposition 2.1 proved -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N15_5Fin
open IGBlueprint IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3Fin

/-- Node 15.5. -/
theorem n15_5
    (K : ℝ) (hK : narrow K) (r : ℝ) (hr : r ∈ Ioc (-2) (-dual K/2)) :
    let k := dual K
    (∃! μ, PlaneArms k r μ) ∧
    ∀ μ, PlaneArms k r μ →
      (∀ᵐ a ∂μ, let D₀ := incident a.2 (-1)
        D₀.ofChord a.2 ∧ D₀.base = Side.left.physicalRay) ∧
      (r = -k/2 → μ.map exchangeArms = μ) ∧
      ∀ r' ∈ Ioc (-2) (-k/2), PlaneArms k r' (μ.map exchangeArms) ↔ r = -k/2 ∧ r' = r :=
  n15_5_of N3_2.Closed.n3_2 (@ExtYu.prop_2_1) K hK r hr

end IGBlueprint.Lib.N15_5Fin
