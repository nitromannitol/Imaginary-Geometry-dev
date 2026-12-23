import IGBlueprint.Lib.ExtZhanLaw

/-! # Images of points under a pushed Loewner flow: the definitions for the limit step -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.ExtYuOne

/-- `Y t` is the image of `x`, seen from the tip, under the flow driven by `W`.
For `x = 0` it is the image of `0⁺`. -/
structure Tk (W : ℝ → ℝ) (x : ℝ) (Y : ℝ → ℝ) : Prop where
  cont : Continuous Y
  zero : Y 0 = x
  pos : ∀ t, 0 < t → 0 < Y t
  int : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => 1 / Y s) volume 0 t
  eq : ∀ t, 0 ≤ t → Y t = x - W t + 2 * ∫ s in (0 : ℝ)..t, 1 / Y s

/-- `W` is `β` pushed to the left at rate `f`. -/
structure Pushed (β f W : ℝ → ℝ) : Prop where
  int : ∀ t, 0 ≤ t → IntervalIntegrable f volume 0 t
  nn : ∀ t, 0 < t → 0 ≤ f t
  eq : ∀ t, 0 ≤ t → W t = β t - ∫ s in (0 : ℝ)..t, f s

/-- `(Y_u - U) / (Y_v - U)`: the side ratio at time `t`. -/
def rq (U Yu Yv : ℝ → ℝ) (t : ℝ) : ℝ := (Yu t - U t) / (Yv t - U t)

/-- The inverse of the side derivative at time `t`. -/
def dq (U Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-∫ s in (0 : ℝ)..t, 2 * (Y s - U s) / (Y s ^ 2 * U s))

end IGBlueprint.Lib.ExtYuOne
