import IGBlueprint.Lib.N56_7FinArc
import IGBlueprint.Lib.N56_7FinEvent
import IGBlueprint.Lib.N20_1

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

/-! # Node 56.7: the steps and their assembly

`StepPair` (half-plane windows visit no boundary point twice), `StepOnce` (so does the disk path while a circle
point is alive), `StepEarly` (with positive probability the tip leaves the circle for good in this time);
`assembly` gives the node. -/

namespace IGBlueprint.Lib.N56_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- The range of the parameters. -/
def Rng (q ρ : ℝ) : Prop := (flowing q ∧ -2 < ρ) ∨ (narrow q ∧ crit q < ρ)

theorem Rng.pos {q ρ : ℝ} (h : Rng q ρ) : 0 < q := by
  rcases h with h | h
  · exact h.1.1
  · linarith [h.1.1]

theorem Rng.crit_lt {q ρ : ℝ} (h : Rng q ρ) : crit q < ρ := by
  rcases h with h | h
  · have := h.1.2; have := h.2; unfold crit; linarith
  · exact h.2

theorem Rng.gt {q ρ : ℝ} (h : Rng q ρ) : -2 < ρ := by
  rcases h with h | h
  · exact h.2
  · have := h.1.1; have := h.2; unfold crit at this; linarith

def StepPair : Prop := ∀ q ρ : ℝ, Rng q ρ → N38_3Fin.Pair q ρ NoDbl

def StepOnce : Prop := ∀ q ρ μ w v : ℝ, sidedStart v → 0 < q → -2 < ρ → N38_3Fin.Pair q ρ NoDbl →
  ∀ᵐ r ∂OneRadial q ρ μ w v, AllGen r.W ∧ OnceW r.W

def StepEarly : Prop := ∀ q ρ μ w v : ℝ, v ∈ Icc (0 : ℝ) (2 * π) → 0 < q → -2 < ρ → crit q < ρ →
  0 < OneRadial q ρ μ w v EarlyOnly

theorem sided_mem {v : ℝ} (hv : sidedStart v) : v ∈ Icc (0 : ℝ) (2 * π) := by
  have := Real.pi_pos
  rcases hv with rfl | rfl
  · exact ⟨by unfold fullTurn; positivity, le_rfl⟩
  · exact ⟨le_rfl, by positivity⟩

/-- **The assembly.** -/
theorem assembly (h1 : StepPair) (h2 : StepOnce) (h3 : StepEarly) (q ρ μ w v : ℝ) (hv : sidedStart v)
    (hq : (flowing q ∧ -2 < ρ) ∨ (narrow q ∧ crit q < ρ)) :
    0 < OneRadial q ρ μ w v {a | a.circleBound 1} := by
  have hR : Rng q ρ := hq
  have hx := sided_mem hv
  refine (h3 q ρ μ w v hx hR.pos hR.gt hR.crit_lt).trans_le (measure_mono_ae ?_)
  filter_upwards [h2 q ρ μ w v hv hR.pos hR.gt (h1 q ρ hR),
    (N20_1.n20_1_from_planeLaw q ρ μ hR.pos hR.gt (N20_0.exists_planeLaw hR.pos hR.gt)).1 w v hx]
    with r hr hl ⟨s, hL, hin⟩
  exact circleBound_of hr.1 hl.1 hL hr.2 hin

end IGBlueprint.Lib.N56_7Fin
