import IGBlueprint.Lib.Stm56_12
import IGBlueprint.S56ExamplesData

/-!
# Node 56.12: ordinary disk argument and the first circle level: the steps and their assembly

`Shared56_12` is the text of the node; it is the same on the shared main. No open input is used. Each step stands alone:

* `ParamStep`: the parameters of the disk flow for every `k < 4`.
* `NumStep`: the numbers at `k = 3`, `a = 3 chi / 2`.
* `LevelStep`: the dimension of the first level (from 56.6, which is proved without inputs).
* `AvoidStep`: a chord with two weights of at least `avoid k` stays in the open half-plane between its ends.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_12Fin

open IGBlueprint

/-- The statement of node 56.12. -/
def Shared56_12 : Prop := ∀ k a β w v : ℝ, flowing k → sidedStart v →
  let p := diskFlow k a β
  p.a = a ∧ p.r = fullTurn*(a-chi k) ∧ (p.good ↔ chi k < a) ∧
  (diskFlow k 0 β).ρ = k-6 ∧ k-6 < -2 ∧
  let x := 3*chi 3/2
  let s := diskFlow 3 x β
  s.ρ = -3/2 ∧ s.r/chi 3 = π ∧ (Seed.flow 3 x β).r/chi 3 = 5*π ∧
  2*lp 3/chi 3 = 3*π ∧ 5*π*chi 3/lam 3-2 = 1/2 ∧
  (∀ᵐ a ∂OneRadial 3 s.ρ (-s.μ) w v,
    dimH (a.originalLevel 1) = ENNReal.ofReal (5/6)) ∧
  ∀ᵐ c ∂adjLaw 3 0 (1/2), c.openTrace ⊆ half

/-- The text of the frozen node. -/
theorem frozen (H : Shared56_12) : IGBlueprint.Lib.Stm.n56_12 := H

/-- **Step 1.** -/
def ParamStep : Prop := ∀ k a β : ℝ, flowing k →
  (diskFlow k a β).a = a ∧ (diskFlow k a β).r = fullTurn*(a-chi k) ∧ ((diskFlow k a β).good ↔ chi k < a) ∧ (diskFlow k 0 β).ρ = k-6

/-- **Step 2.** -/
def NumStep : Prop := ∀ β : ℝ, (diskFlow 3 (3*chi 3/2) β).ρ = -3/2 ∧ (diskFlow 3 (3*chi 3/2) β).r/chi 3 = π ∧
  (Seed.flow 3 (3*chi 3/2) β).r/chi 3 = 5*π ∧ 2*lp 3/chi 3 = 3*π ∧ 5*π*chi 3/lam 3-2 = 1/2

/-- **Step 3.** -/
def LevelStep : Prop := ∀ μ w v : ℝ, sidedStart v → ∀ᵐ a ∂OneRadial 3 (-3/2) (-μ) w v, dimH (a.originalLevel 1) = ENNReal.ofReal (5/6)

/-- **Step 4.** -/
def AvoidStep : Prop := ∀ k l r : ℝ, ordinary k → -2 < l → -2 < r → avoid k ≤ l → avoid k ≤ r → ∀ᵐ c ∂adjLaw k l r, c.openTrace ⊆ half

/-- **The assembly.** -/
theorem assembly (h1 : ParamStep) (h2 : NumStep) (h3 : LevelStep) (h4 : AvoidStep) : Shared56_12 := by
  intro k a β w v hk hv
  obtain ⟨a1, a2, a3, a4⟩ := h1 k a β hk
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2 β
  refine ⟨a1, a2, a3, a4, by linarith [hk.2], b1, b2, b3, b4, b5, ?_, ?_⟩
  · rw [b1]
    exact h3 _ w v hv
  · exact h4 3 0 (1/2) (by unfold ordinary; norm_num) (by norm_num) (by norm_num) (by unfold avoid; norm_num) (by unfold avoid; norm_num)

end IGBlueprint.Lib.N56_12Fin
