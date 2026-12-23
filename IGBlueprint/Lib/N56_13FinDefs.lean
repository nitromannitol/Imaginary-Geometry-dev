import IGBlueprint.Lib.Stm56_13
import IGBlueprint.S56ExamplesData
import IGBlueprint.Lib.N38_6FinDefs
import IGBlueprint.Lib.N38_3FinAlive

/-!
# Node 56.13: impossible angles and two different second levels: the steps and their assembly

`Shared56_13` is the text of the node; it is the same on the shared main. No open input is used. Each step stands alone:

* `NumStep`: the three numbers.
* `PlaneStep`: at `k = 2`, `ρ = -1` the ray visits no point other than `0` twice (56.6).
* `BankStep`: at `K = 8`, `ρ = 2` the second level on the two banks is countable and not empty (the proved steps of 55.1).
* `PlainStep`: the disk path of a Brownian driver of variance eight (`ρ = 0`) visits no point of the circle at three times, as long as a circle
  point is alive (`Pln`).
* `GapStep`: from an open initial gap the disk path with `ρ = 2` visits no point of the circle at three times (`T3`), by Girsanov.
* `StartStep`: arbitrarily early restarts with `T3` from every initial gap.
* `BackStep` (deterministic): from early restarts to the whole path.
* `FirstStep`: 38.3 for both sided starts: no first visit on the forced side, and a point on the other side which is visited twice.
* `ReadStep` (deterministic): the visits of the path at a circle point are times of the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_13Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_6Fin (Vis)
open IGBlueprint.Lib.N38_3Fin (Live)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)

/-- The statement of node 56.13. -/
def Shared56_13 : Prop := ∀ μ w v : ℝ, sidedStart v →
  twoAngle π = 1 ∧ lam 2 / chi 2 = π ∧
  ((2+2)*lam 8-period 2/2)/chi 2 = π ∧
  (∀ᵐ a ∂wpLaw 2 (-1) μ,
    let E := a.path.exactLevel ({0}ᶜ) 2
    E = ∅ ∧ dimH E = 0) ∧
  (let p := counterSource 8 2 μ
   ∀ᵐ h ∂wpField p.r,
     let X := (conicalPath 8 p h.rep).map expPacked
     let E := X.exactLevel (bankUnion p (sectorWalls p h.rep)) 2
     E.Nonempty ∧ E.Countable ∧ dimH E = 0) ∧
  ∀ᵐ a ∂OneRadial 8 2 (-μ) w v, a.firstCircle true = ∅ ∧
    (a.typeLevel false 2).Nonempty

/-- The text of the frozen node. -/
theorem frozen (H : Shared56_13) : IGBlueprint.Lib.Stm.n56_13 := H

/-- No point of the circle is visited at three times up to a time at which a circle point is alive. -/
def Pln (W : Angle) : Prop := ∀ a T : ℚ, 0 < T → Live W a T → ∀ s t u : ℝ≥0, s < t → t < u → (u : ℝ) ≤ T →
  radialTip W s = radialTip W t → radialTip W t = radialTip W u → radialTip W s ∉ circle

/-- No point of the circle other than the start is visited at three times. -/
def T3 (W : Angle) : Prop := ∀ z ∈ circle, z ≠ cis (W 0) → ¬ Vis W 3 z

/-! ### The steps -/

/-- **Step 1.** -/
def NumStep : Prop := twoAngle π = 1 ∧ lam 2 / chi 2 = π ∧ ((2+2)*lam 8-period 2/2)/chi 2 = π

/-- **Step 2.** -/
def PlaneStep : Prop := ∀ μ : ℝ, ∀ᵐ a ∂wpLaw 2 (-1) μ, a.path.exactLevel ({0}ᶜ) 2 = ∅

/-- **Step 3.** -/
def BankStep : Prop := ∀ μ : ℝ, ∀ᵐ h ∂wpField (counterSource 8 2 μ).r,
  let E := ((conicalPath 8 (counterSource 8 2 μ) h.rep).map expPacked).exactLevel
    (bankUnion (counterSource 8 2 μ) (sectorWalls (counterSource 8 2 μ) h.rep)) 2
  E.Nonempty ∧ E.Countable

/-- **Step 4.** -/
def PlainStep : Prop := ∀ w : ℝ, ∀ᵐ r ∂OneRadial 8 0 0 w fullTurn, Pln r.W

/-- **Step 5.** -/
def GapStep : Prop := PlainStep → ∀ μ w : ℝ, ∀ x ∈ Ioo 0 (2 * π), ∀ᵐ r ∂OneRadial 8 2 μ w x, T3 r.W

/-- **Step 6.** -/
def StartStep : Prop := ∀ μ : ℝ, (∀ w, ∀ x ∈ Ioo 0 (2 * π), ∀ᵐ r ∂OneRadial 8 2 μ w x, T3 r.W) →
  ∀ w, ∀ x ∈ Icc 0 (2 * π), ∀ᵐ r ∂OneRadial 8 2 μ w x, ∀ ε > 0, ∃ τ < ε, T3 (shiftW r.W τ)

/-- **Step 7.** -/
def BackStep : Prop := ∀ W : Angle, AllGen W → (∀ ε > 0, ∃ τ < ε, T3 (shiftW W τ)) → T3 W

/-- **Step 8.** -/
def FirstStep : Prop := ∀ μ w v : ℝ, sidedStart v → ∀ᵐ r ∂OneRadial 8 2 μ w v, AllGen r.W ∧ Tendsto r.tip atTop (𝓝 0) ∧
  r.firstCircle true = ∅ ∧ ∃ z ∈ r.firstCircle false, 2 ≤ r.path.visits (pt z)

/-- **Step 9.** -/
def ReadStep : Prop := ∀ r : Radial, AllGen r.W → Tendsto r.tip atTop (𝓝 0) → ∀ z ∈ circle,
  3 ≤ r.path.visits (pt z) → Vis r.W 3 z

/-- **The assembly.** -/
theorem assembly (h1 : NumStep) (h2 : PlaneStep) (h3 : BankStep) (h4 : PlainStep) (h5 : GapStep) (h6 : StartStep) (h7 : BackStep)
    (h8 : FirstStep) (h9 : ReadStep) : Shared56_13 := by
  intro μ w v hv
  refine ⟨h1.1, h1.2.1, h1.2.2, ?_, ?_, ?_⟩
  · filter_upwards [h2 μ] with a ha
    exact ⟨ha, by rw [ha, dimH_empty]⟩
  · filter_upwards [h3 μ] with h hh
    exact ⟨hh.1, hh.2, hh.2.dimH_zero⟩
  · have hx : v ∈ Icc (0 : ℝ) (2 * π) := by
      rcases hv with rfl | rfl
      · exact ⟨by unfold fullTurn; positivity, le_rfl⟩
      · exact ⟨le_rfl, by positivity⟩
    filter_upwards [h8 (-μ) w v hv, h6 (-μ) (h5 h4 (-μ)) w v hx] with r ⟨hA, hl, a1, z, hz, a2⟩ a3
    refine ⟨a1, z, hz, le_antisymm (not_lt.1 fun h => ?_) (by exact_mod_cast a2)⟩
    have h' : (3 : ℕ∞) ≤ r.path.visits (pt z) := by
      have := Order.add_one_le_of_lt h
      exact_mod_cast this
    exact h7 r.W hA a3 z hz.1 hz.2.1 (h9 r hA hl z hz.1 h')

end IGBlueprint.Lib.N56_13Fin
