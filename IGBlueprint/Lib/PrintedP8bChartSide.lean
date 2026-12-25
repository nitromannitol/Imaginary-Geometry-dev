import IGBlueprint.Lib.N29_13FinLoop
import IGBlueprint.Lib.N27_3FinArg

/-!
# Signs of the two sides, and secants in a chart

The two sides have opposite signs, and `cl_mem` says when the secant of two points of a chart lies on a closed side.
-/

set_option autoImplicit false
noncomputable section

open Metric

namespace IGBlueprint.Lib.PrintedP8bLoopGap

open IGBlueprint
open IGBlueprint.Lib.N29_13Fin

variable {x : ℂ} {ρ : ℝ} {G : ℂ → ℂ} {Λ : ℂ → ℂ → ℝ} {e : Side}

theorem sign_opp (e : Side) : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]

theorem sign_mul_self (e : Side) : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]

theorem turn_pos : 0 < fullTurn := by unfold fullTurn; positivity

/-- The secant from `q` to `w` in the chart lies on the closed side `e`. -/
theorem cl_mem (hc : Chart x ρ G Λ) {q w : ℂ} (hq : q ∈ ball x ρ) (hw : w ∈ ball x ρ) (hne : w ≠ q)
    (h : 0 ≤ -e.sign * ((G w).im - (G q).im)) : G w - G q ∈ Cl e :=
  ⟨by rw [Complex.sub_im]; exact h, sub_ne_zero.2 fun h' => hne (hc.inj hw hq h')⟩

end IGBlueprint.Lib.PrintedP8bLoopGap
