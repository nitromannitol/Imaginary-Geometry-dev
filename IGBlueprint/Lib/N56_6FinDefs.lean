import IGBlueprint.Lib.Stm56_6
import IGBlueprint.S56OrdinaryData
import IGBlueprint.Lib.N38_6FinDefs

/-!
# Node 56.6: ordinary plane and original-circle spectra: the statement and its steps

`Shared56_6` is the text of the node; it is the same on the shared main. No open input is used; in particular neither 56.2 nor 56.4 is needed.

`Lv W j`: the points of the original circle, other than the start, with at least `j` visits. `Dm k ρ W`: near each of its points `Lv W j` has the
dimension `d_j`, for `1 ≤ j < M`.

The steps; each of them stands alone:
* `TraceStep`: the lower bound `1 + k/8` for the dimension of the trace. `PlaneStep`: the levels in the plane.
* `DiskStep`: the maximal number of visits in the disk, from the plane (the proof of 38.6 works for every variance).
* `CutStep`: `Dm` for the reciprocal path of the plane ray at the cut `0`.
* `AllStep`: from the ray to early restarts from all starts, for each property which is invariant under turns. `BackStep` (deterministic).
* `FirstStep`: a sided path visits the original circle.
* `RichStep`: the plane ray has cuts at which the highest level is not empty.
* `DriftStep`, `TurnStep`, `HitStep`, `LawStep`: if the highest level is almost surely empty from one sided start, then it is so from every start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_6Fin (Vis)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)

/-- The statement of node 56.6. -/
def Shared56_6 : Prop := ∀ k ρ μ : ℝ, flowing k → -2 < ρ →
  let r := (ρ+2)*lam k
  let M := sourceMax k r
  (∀ᵐ a ∂wpLaw k ρ μ, planeLevels k r a) ∧
  (∀ w, ∀ v ∈ Icc 0 fullTurn, ∀ᵐ a ∂OneRadial k ρ (-μ) w v, diskMultiplicity a M) ∧
  ordinaryCircle k ρ (-μ) M

/-- The text of the frozen node. -/
theorem frozen (H : Shared56_6) : IGBlueprint.Lib.Stm.n56_6 := H

/-- The maximal number of visits. -/
def Mx (k ρ : ℝ) : ℕ := sourceMax k ((ρ+2)*lam k)

/-- The points of the circle other than the start with at least `j` visits. -/
def Lv (W : Angle) (j : ℕ) : Set ℂ := {z ∈ circle | z ≠ cis (W 0) ∧ Vis W j z}

/-- **The local dimensions.** -/
def Dm (k ρ : ℝ) (W : Angle) : Prop := ∀ j : ℕ, 1 ≤ j → j < Mx k ρ → ∀ U : Set ℂ, IsOpen U → (Lv W j ∩ U).Nonempty →
  dimH (Lv W j ∩ U) = ENNReal.ofReal (circleDimension k ρ j)

/-- The property does not depend on the start angle. -/
def Inv (p : Angle → Prop) : Prop := ∀ (W : Angle) (c : ℝ), AllGen W → AllGen (fun t => c + W t) → p W → p fun t => c + W t

/-! ### The plane -/

/-- **Step 1.** -/
def TraceStep : Prop := ∀ p : Seed, p.good → p.q < 4 → ∀ᵐ e ∂p.rayLaw, ENNReal.ofReal (1 + p.q/8) ≤ dimH (range e.η)

/-- **Step 2.** -/
def PlaneStep : Prop := TraceStep → ∀ k ρ μ : ℝ, flowing k → -2 < ρ → ∀ᵐ a ∂wpLaw k ρ μ, planeLevels k ((ρ+2)*lam k) a

/-- **Step 3.** -/
def DiskStep : Prop := ∀ (q ρ μ : ℝ) (M : ℕ), 0 < q → -2 < ρ → (∀ᵐ a ∂wpLaw q ρ μ, planeMultiplicity a M) →
  ∀ w, ∀ v ∈ Icc 0 fullTurn, ∀ᵐ a ∂OneRadial q ρ (-μ) w v, diskMultiplicity a M

/-! ### The local dimensions on the circle -/

/-- **Step 4.** -/
def CutStep : Prop := ∀ k ρ μ : ℝ, flowing k → -2 < ρ → ∀ᵐ e ∂wpLaw k ρ μ, Dm k ρ (e.inward 0).W

/-- **Step 5.** -/
def AllStep : Prop := ∀ p, Inv p → ∀ q ρ μ : ℝ, 0 < q → -2 < ρ → (∀ᵐ a ∂wpLaw q ρ μ, p (a.inward 0).W) →
  ∀ w, ∀ x ∈ Icc 0 (2 * π), ∀ᵐ r ∂OneRadial q ρ (-μ) w x, ∀ ε > 0, ∃ τ < ε, p (shiftW r.W τ)

/-- **Step 6.** -/
def BackStep : Prop := ∀ (k ρ : ℝ) (W : Angle), AllGen W → (∀ ε > 0, ∃ τ < ε, Dm k ρ (shiftW W τ)) → Dm k ρ W

/-- **Step 7.** -/
def InvStep : Prop := ∀ k ρ : ℝ, Inv (Dm k ρ)

/-! ### Attainment -/

/-- **Step 8.** -/
def FirstStep : Prop := ∀ q ρ μ w v : ℝ, flowing q → -2 < ρ → ρ < avoid q → sidedStart v → ∀ᵐ r ∂OneRadial q ρ μ w v, (Lv r.W 1).Nonempty

/-- **Step 9.** -/
def RichStep : Prop := ∀ k ρ μ : ℝ, flowing k → -2 < ρ → 2 ≤ Mx k ρ → ∀ᵐ e ∂wpLaw k ρ μ, ∃ s : ℚ, (Lv (e.inward s).W (Mx k ρ - 1)).Nonempty

/-- **Step 10.** The drift does not matter for an almost surely empty level. -/
def DriftStep : Prop := ∀ (q ρ μ μ' w x : ℝ) (m : ℕ), 0 < q → -2 < ρ → x ∈ Icc 0 (2 * π) →
  (∀ᵐ r ∂OneRadial q ρ μ w x, Lv r.W m = ∅) → ∀ᵐ r ∂OneRadial q ρ μ' w x, Lv r.W m = ∅

/-- **Step 11.** Reflection and turns. -/
def TurnStep : Prop := ∀ (q ρ μ w x : ℝ) (m : ℕ), 0 < q → -2 < ρ → x ∈ Icc 0 (2 * π) →
  (∀ᵐ r ∂OneRadial q ρ μ w x, Lv r.W m = ∅) →
  (∀ w', ∀ᵐ r ∂OneRadial q ρ μ w' x, Lv r.W m = ∅) ∧ ∀ w', ∀ᵐ r ∂OneRadial q ρ (-μ) w' (2 * π - x), Lv r.W m = ∅

/-- **Step 12.** The restart at the first collision. -/
def HitStep : Prop := ∀ (k ρ μ : ℝ) (m : ℕ), flowing k → -2 < ρ → 1 ≤ m → m < Mx k ρ →
  (∀ v, sidedStart v → ∀ w, ∀ᵐ r ∂OneRadial k ρ μ w v, Lv r.W m = ∅) →
  ∀ w, ∀ x ∈ Icc 0 (2 * π), (∀ᵐ r ∂OneRadial k ρ μ w x, Dm k ρ r.W) → ∀ᵐ r ∂OneRadial k ρ μ w x, Lv r.W m = ∅

/-- **Step 13.** From all starts to all rational cuts of the ray. -/
def LawStep : Prop := ∀ (q ρ μ : ℝ) (m : ℕ), 0 < q → -2 < ρ → 1 ≤ m → (∀ w, ∀ x ∈ Icc 0 (2 * π), ∀ᵐ r ∂OneRadial q ρ (-μ) w x, Lv r.W m = ∅) →
  ∀ᵐ e ∂wpLaw q ρ μ, ∀ s : ℚ, Lv (e.inward s).W m = ∅

end IGBlueprint.Lib.N56_6Fin
