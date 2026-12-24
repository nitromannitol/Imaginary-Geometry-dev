import IGBlueprint.Lib.N72_8FinRidDefs
import IGBlueprint.Lib.N28_2P3FibField

/-!
# Node 72.8: rides and turns

`rides_turn`: `Goi.Rides` does not see whole turns: the lift of the map of a ride is fixed only up to a multiple of `2π`, and this multiple goes into the angle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Goi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample)

variable {C : Set Sample} {k θ : ℝ} {W : Window} {g : Fld W} {A : Curve} {t : ℝ}

theorem lift_turn {S : Set ℂ} {φ : ℂ → ℂ} {a : ℂ → ℝ} (h : Lift S φ a) (m : ℤ) : Lift S φ fun z => a z + 2 * π * m := by
  refine ⟨h.1.add continuousOn_const, fun z hz => ⟨(h.2 z hz).1, ?_⟩⟩
  have h1 := (h.2 z hz).2
  have h2 : cis (a z + 2 * π * m) = cis (a z) := by
    unfold cis
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩
  rw [h2]; exact h1

/-- **The angle of a ride counts only up to whole turns.** -/
theorem rides_turn (h : Rides C k θ g A t) (m : ℤ) : Rides C k (θ + 2 * π * m) g A t := by
  obtain ⟨v, X, h, φ, a, s₀, ρ, ε, κ, r⟩ := h
  have hp : points (win (ball (X.η s₀.toNNReal) ρ)) = ball (X.η s₀.toNNReal) ρ := isOpen_ball.interior_eq
  refine ⟨v, X, h, φ, fun z => a z + 2 * π * m, s₀, ρ, ε, κ, { r with lift := lift_turn r.lift m, fld := ?_ }⟩
  have e : coordField (win (ball (X.η s₀.toNNReal) ρ)) φ (fun z => a z + 2 * π * m) (chi k) g =
      shift (coordField (win (ball (X.η s₀.toNNReal) ρ)) φ a (chi k) g) (-(chi k * (2 * π * m))) := by
    unfold coordField
    rw [← N28_2P3.pullAdd_const (by rw [hp]; exact r.diff) (by rw [hp]; exact r.inj) (by rw [hp]; exact r.maps)
      (by rw [hp]; exact continuousOn_const.mul r.lift.1)]
    congr 1; funext z; ring
  rw [r.fld, e, N21_2Fin.shift_shift]
  congr 1; ring

end IGBlueprint.Lib.N72_8Fin.Goi
