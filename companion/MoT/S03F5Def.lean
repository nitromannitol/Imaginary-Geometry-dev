import MoT.Anc6Def
import MoT.S03F3Def

/-!
# Words for the mixed field on the half-strip (text §3.2, after `eq:ou`)

The mixed field `Anc6.mixField` on `x > 0`, zero on the cut `x = 0` and free on the two sides, is
`b(x) + ∑_{n ≥ 1} a_n(x) cos (n y)`: `b` is Brownian motion of variance rate two from zero, and
`a_n(x) = Y_n(x) - e^{-n x} Y_n(0)` with `Y_n` the stationary modes of `eq:ou`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F5

/-- `Y(x) - e^{-n x} Y(0)` on `x ≥ 0`: the mode "started at zero". -/
def startMode (n : ℕ) (Y : C(ℝ, ℝ)) : HalfPath where
  toFun t := Y t - Real.exp (-(n * (t : ℝ))) * Y 0
  continuous_toFun := by fun_prop

/-- Brownian motion of variance rate two from zero. -/
def mixRad : Measure HalfPath := wiener.map fun w => √2 • w

/-- The law of the `n`-th mode started at zero: centered Gaussian of covariance
`(2/n) (e^{-n|s-t|} - e^{-n(s+t)})` (`S03F5.mixMode_spec`). -/
def mixMode (n : ℕ) : Measure HalfPath := (S03F3.modeLaw 2 n).map (startMode n)

/-- The radial path and the modes `1, 2, …`, all independent; index `n` stands for the mode `n + 1`. -/
def mixPaths : Measure (HalfPath × (ℕ → HalfPath)) :=
  mixRad.prod (Measure.infinitePi fun n : ℕ => mixMode (n + 1))

/-- `G = b(x) + ∑_{n ≥ 1} a_n(x) cos (n y)` on the half-strip `x > 0`, all paths zero at zero. The series
converges absolutely on every test, and `∑ n^{-1} sup_{[0,R]} |a_n| < ∞` for every `R`; this makes the paths
unique (`HalfSeries.unique`). Index `n` stands for the mode `n + 1`. -/
structure HalfSeries (b : HalfPath) (a : ℕ → HalfPath) (G : Fld Anc6.rightStrip) : Prop where
  rad_zero : b 0 = 0
  mode_zero : ∀ n, a n 0 = 0
  sum : ∀ φ : Test Anc6.rightStrip, HasSum (fun n : ℕ =>
    ∫ z, a n z.re.toNNReal * Real.cos (((n : ℝ) + 1) * z.im) * φ z)
      (G φ - ∫ z, b z.re.toNNReal * φ z)
  tame : ∀ R : ℝ≥0, ∃ M : ℕ → ℝ, (∀ n, ∀ t ≤ R, |a n t| ≤ M n) ∧ Summable fun n => M n / ((n : ℝ) + 1)

end MoT.S03F5
