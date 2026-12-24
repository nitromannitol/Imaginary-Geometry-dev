import IGBlueprint.S15ArmsData
import IGBlueprint.Arms
import IGBlueprint.Lib.N15_6S
import IGBlueprint.Lib.N15_5Root
import IGBlueprint.Lib.N15_7Root
import IGBlueprint.Lib.N15_8Fin
import IGBlueprint.Lib.N15_5Closed

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 15.5. The left-component chart in PlaneArms is oriented from
infinity to zero, so its left shore is the first, already drawn arc. -/
theorem n15_5 (K : ℝ) (hK : narrow K) (r : ℝ) (hr : r ∈ Ioc (-2) (-dual K/2)) :
    let k := dual K
    (∃! μ, PlaneArms k r μ) ∧
    ∀ μ, PlaneArms k r μ →
      (∀ᵐ a ∂μ, let D₀ := incident a.2 (-1)
        D₀.ofChord a.2 ∧ D₀.base = Side.left.physicalRay) ∧
      (r = -k/2 → μ.map exchangeArms = μ) ∧
      ∀ r' ∈ Ioc (-2) (-k/2), PlaneArms k r' (μ.map exchangeArms) ↔ r = -k/2 ∧ r' = r := by
  exact IGBlueprint.Lib.N15_5Fin.n15_5 K hK r hr

/-- 15.6. The lower seed is arbitrary in the physical strip. The
coordinate of the landing is strictly less than -1 and finite. -/
theorem n15_6 (K : ℝ) (hK : narrow K) (z : ℝ) :
    let k := dual K
    HasLawOn (stripGff k) (stripFlow k z) (chordal k (outgoing k)) ∧
    ∀ᵐ c ∂chordal k (outgoing k), landed c := by
  exact IGBlueprint.Lib.N15_6P.n15_6_run K hK z

/-- 15.7. The open flank of one gap strictly contains the closed arc. -/
theorem n15_7 (K : ℝ) (hK : narrow K) (μ : Measure Arms)
    (h : PlaneArms (dual K) (-dual K/2) μ) :
    (∀ᵐ z ∂μ, overOne z.2) ∧ Positive μ {z | overOne z.2 ∧ freeArc z} := by
  exact IGBlueprint.Lib.N15_7.n15_7_root K hK μ h

/-- 15.8. Both arms are functions of the same field. The relative
two-half-turn correction is anchored on the floor. The reflection
also exchanges the incoming and outgoing marked components. -/
theorem n15_8 (K : ℝ) (hK : narrow K) (z : ℝ) :
    let k := dual K
    HasLawOn (stripGff k) (stripGraphPair k z) (stripArms k) ∧
    (stripArms k).map reflectArms = stripArms k ∧
    ∀ᵐ a ∂stripArms k, reflectionPockets a := by
  exact Lib.N15_8Fin.n15_8 K hK z

end IGBlueprint
