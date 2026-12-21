import IGBlueprint.PlaneGrowth
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Algebra.Order.Floor

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N29_1
open IGBlueprint

theorem connected_turn_constant {X : Type} [TopologicalSpace X] {U : Set X}
    (hU : IsPreconnected U) {d : X → ℝ} (hd : ContinuousOn d U)
    (hint : ∀ x ∈ U, ∃ j : ℤ, d x = j * fullTurn) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    d x = d y := by
  have hturn : 0 < fullTurn := by unfold fullTurn; positivity
  let j := fun z => ⌊d z / fullTurn⌋
  have hj : ∀ z ∈ U, (j z : ℝ) = d z / fullTurn := by
    intro z hz
    obtain ⟨n, hn⟩ := hint z hz
    have h : d z / fullTurn = n := by rw [hn, mul_div_cancel_right₀ _ hturn.ne']
    simp [j, h]
  have hjc : ContinuousOn j U := Int.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff.2
    ((hd.div_const _).congr hj)
  have heq := hU.constant hjc hx hy
  have := (hj x hx).symm.trans ((congrArg (fun k : ℤ => (k : ℝ)) heq).trans (hj y hy))
  exact (div_left_inj' hturn.ne').mp this

end IGBlueprint.Lib.N29_1
