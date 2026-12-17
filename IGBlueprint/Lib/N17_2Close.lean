import IGBlueprint.Lib.N17_2Cut
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N1_2Chart

/-!
# Node 17.2: the chamber induction and the root chamber

`reverseLaw_eq_of_step` runs the induction over the number of moves, from the base case
`N17_2Raw.coupledOn_zero` and a step hypothesis in the form of `chamber_step`, and reads the
result in the root chamber `root = ⟨half, pt 0, pole⟩`, whose chart reads every invariant law
as itself (`inChart_root`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N17_2Close

open IGBlueprint IGBlueprint.Lib.CoupledOn

/-- The root chamber. -/
def root : Chamber := ⟨half, pt 0, pole⟩

theorem stripChart_id : StripChart id half (pt 0) pole := by
  have e : localCoord id = id := funext fun _ => rfl
  refine ⟨⟨⟨⟨N1_2.isRegion_half, N1_2.isRegion_half, bijOn_id half, continuousOn_id, ?_⟩,
    continuousOn_id⟩, rfl, rfl⟩, injOn_id _⟩
  intro z _ _
  rw [e]
  exact differentiableAt_id

theorem root_marked : root.marked := ⟨id, stripChart_id⟩

theorem inChart_root {μ : Measure Curve} (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) μ = μ)
    (htr : ∀ᵐ c ∂μ, c.trace ⊆ closure half) : inChart root.chart μ = μ := by
  have hc : StripChart root.chart half (pt 0) pole := Classical.epsilon_spec root_marked
  rw [N17_2Chart.inChart_eq_of_stripChart hdil htr N17_2Comp.pole_not_mem_half hc
    stripChart_id]
  unfold inChart
  simp only [N1_1.map_id, Measure.map_id']

/-- **The induction and the closing**, given the step of the induction. -/
theorem reverseLaw_eq_of_step (P : Measure Curve) [IsProbabilityMeasure P]
    [IsProbabilityMeasure (reverseLaw P)]
    (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) P = P)
    (htr : ∀ᵐ c ∂P, c.trace ⊆ closure half)
    (step : ∀ ε > 0, ∀ m : ℕ, (∀ C : Chamber, C.marked → C.U ⊆ half →
        CoupledOn (N17_2Raw.E32 ε m) (inChart C.chart (reverseLaw P)) (inChart C.chart P)) →
      ∀ C : Chamber, C.marked → C.U ⊆ half →
        CoupledOn (N17_2Raw.E32 ε (m + 1)) (inChart C.chart (reverseLaw P))
          (inChart C.chart P)) :
    reverseLaw P = P := by
  have hcouple : ∀ ε > 0, ∀ m : ℕ, ∀ C : Chamber, C.marked → C.U ⊆ half →
      CoupledOn (N17_2Raw.E32 ε m) (inChart C.chart (reverseLaw P)) (inChart C.chart P) := by
    intro ε hε m
    induction m with
    | zero =>
      intro C _ _
      unfold inChart
      exact N17_2Raw.coupledOn_zero ε _ _
    | succ m ih => exact step ε hε m ih
  refine N17_2Raw.reverseLaw_eq_of_coupledOn P fun ε hε m => ?_
  have h := hcouple ε hε m root root_marked subset_rfl
  rwa [inChart_root hdil htr,
    inChart_root (N17_2Rev.reverseLaw_dil P hdil) (N17_2Raw.reverseLaw_trace P htr)] at h

end IGBlueprint.Lib.N17_2Close
