import MoT.S08IC

/-!
# 15.A22: words

All stopping rules are functionals of the driver, a continuous path `w`. For `x ≥ 0` let `V_x(t)` be the image of `x` at the time `t` (the image of the
swallowed part if `x` is swallowed).
* `drv a`: the driver of a stage. `im x w t = V_x(t)`; `gp x w t = V_x(t) - V_0(t)`: this is `0` exactly after the swallowing of `x`.
* `sw q w`: the first time at which `q` is swallowed (`0` if there is none).
* `capT n x w`: the first time with `gp x ≤ 1/(n+1)`, at most `n`.
* `lcl β w`: the local time of the zeros of `V_0 - w`, as a limit of counts. `gridT β n v w`: the first grid time with local time above `v`.
* `mart k r x w t`: the martingale `g_t'(x) (V_x - w)^{-4/k} (V_x - V_0)^{-2r/k}`, which adds the force `-4` at `x`.
* `Loc S`: the rule `S` depends only on the path up to `S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A22

open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

/-- Continuous drivers. -/
abbrev Dr := C(ℝ≥0, ℝ)

/-- The driver of a stage, made continuous. -/
def drv (a : Stage) : Dr := ⟨Lib.StageLaw.reg a.W, Lib.StageLaw.continuous_reg _⟩

/-- The driver as a function on the line. -/
def rl (w : Dr) : ℝ → ℝ := fun s => w s.toNNReal

theorem continuous_rl (w : Dr) : Continuous (rl w) := w.continuous.comp continuous_real_toNNReal

/-- The image of `x`. -/
def im (x : ℝ) (w : Dr) : Dr := ⟨fun t => rightImg (rl w) x t, Lib.N6_1.continuous_rightImg_nn (continuous_rl w) x⟩

/-- The gap between the image of `x` and the image of `0`. -/
def gp (x : ℝ) (w : Dr) : Dr := im x w - im 0 w

/-- The gap between the image of `0` and the driver: its zeros are the contacts. -/
def gap0 (w : Dr) : Dr := im 0 w - w

/-- The swallowing time of `q`. -/
def sw (q : ℝ) (w : Dr) : ℝ≥0 := S08F.hit (gp q w)

/-- The function whose first zero is `capT`. -/
def capF (n : ℕ) (x : ℝ) (w : Dr) : Dr :=
  ⟨fun t => min (max ((n : ℝ) - t) 0) (max (gp x w t - 1 / ((n : ℝ) + 1)) 0), by fun_prop⟩

/-- The first time at which the gap of `x` is at most `1/(n+1)`, cut at `n`. -/
def capT (n : ℕ) (x : ℝ) (w : Dr) : ℝ≥0 := S08F.hit (capF n x w)

/-- The local time of the contacts. -/
def lcl (β : ℝ) (w : Dr) (t : ℝ≥0) : ℝ := S08I.clk β (gap0 w) t

/-- The grid. -/
def gr (n m : ℕ) : ℝ≥0 := (m : ℝ≥0) / ((n : ℝ≥0) + 1)

theorem exists_grid (β : ℝ) (n : ℕ) (v : ℝ≥0) (w : Dr) : ∃ m : ℕ, (v : ℝ) < lcl β w (gr n m) ∨ (n : ℝ≥0) ≤ gr n m :=
  ⟨n * (n + 1), Or.inr (by
    unfold gr
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_div_cancel_right₀ _ (by positivity)])⟩

/-- The first time of the grid of mesh `1/(n+1)` at which the local time is above `v` (or the time is at least `n`). -/
def gridT (β : ℝ) (n : ℕ) (v : ℝ≥0) (w : Dr) : ℝ≥0 := gr n (Nat.find (exists_grid β n v w))

/-- The stopping rule of the change of measure. -/
def stp (β : ℝ) (n : ℕ) (v : ℝ≥0) (x : ℝ) (w : Dr) : ℝ≥0 := min (gridT β n v w) (capT n x w)

/-- The martingale which adds the force `-4` at `x` to the forces `r` at `0+`. -/
def mart (k r x : ℝ) (w : Dr) (t : ℝ≥0) : ℝ :=
  Lib.N6_1.dflow (rl w) x t * (im x w t - w t) ^ (-(4 / k)) * gp x w t ^ (-(2 * r / k))

/-- A rule which sees only the path up to itself. -/
def Loc (S : Dr → ℝ≥0) : Prop := ∀ w w' : Dr, (∀ u ≤ S w, w u = w' u) → S w' = S w

/-- The path stopped at `t`. -/
def stopD (w : Dr) (t : ℝ≥0) : Dr := ⟨fun u => w (min t u), w.continuous.comp (continuous_const.min continuous_id)⟩

end MoT.S15A22
