import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N76_1FinRefl
import Mathlib
import MoT.SrfRad

/-!
# Words for the radial and lateral parts of the free field (text §3.2, `eq:ou`)

A field on `ℍ` or `ℂ` is read in the chart `z = e^{x+iy}`: `x = log |z|`, `y = arg z`. The free field pinned
on the unit (semi)circle is `X(log |z|) + Y`, with `X` a two-sided Brownian motion and `Y` the lateral
field, a series of independent stationary Ornstein-Uhlenbeck processes times `cos (n y)`, `sin (n y)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F3

/-! ## The processes -/

/-- The two-sided path of variance rate `v` made of two Brownian motions; it is `0` at `0`. The two paths
are the first two of the sample space `TwoSided`. -/
def radPath (v : ℝ) (b : TwoSided) : C(ℝ, ℝ) where
  toFun x := √v * ((b.1 x.toNNReal - b.1 0) + (b.2.1 0 (-x).toNNReal - b.2.1 0 0))
  continuous_toFun := by fun_prop

/-- The law of two-sided Brownian motion of variance rate `v`, zero at zero. -/
def radLaw (v : ℝ) : Measure C(ℝ, ℝ) := twoSided.map (radPath v)

/-- `√(v/n) e^{-n x} w(e^{2 n x})`: the stationary Ornstein-Uhlenbeck path driven by the path `w`. -/
def modePath (v : ℝ) (n : ℕ) (w : HalfPath) : C(ℝ, ℝ) where
  toFun x := √(v / n) * (Real.exp (-(n * x)) * w (Real.exp (2 * (n * x))).toNNReal)
  continuous_toFun := by fun_prop

/-- The law of the `n`-th mode: the stationary centered Gaussian process with covariance
`(v/n) e^{-n|s-t|}` (`S03F3.modeLaw_spec`). -/
def modeLaw (v : ℝ) (n : ℕ) : Measure C(ℝ, ℝ) := wiener.map (modePath v n)

/-! ## Fields from processes -/

/-- The field `X(log |z|)`. -/
def radFld (U : Window) (X : C(ℝ, ℝ)) : Fld U := regular U fun z => X (Real.log ‖z‖)

/-- `cos ((n+1) y)` for `(n, true)`, `sin ((n+1) y)` for `(n, false)`. -/
def ang (i : ℕ × Bool) (y : ℝ) : ℝ :=
  if i.2 then Real.cos (((i.1 : ℝ) + 1) * y) else Real.sin (((i.1 : ℝ) + 1) * y)

/-- The processes `a i` grow so slowly in the frequency that the series can be integrated and
summed: `∑ n^{-2} sup_{|x| ≤ R} |a_n(x)| < ∞` for every `R`. -/
def Tame {ι : Type} (fr : ι → ℕ) (a : ι → C(ℝ, ℝ)) : Prop :=
  ∀ R : ℝ, ∃ M : ι → ℝ, (∀ i x, |x| ≤ R → |a i x| ≤ M i) ∧ Summable fun i => M i / ((fr i : ℝ) + 1) ^ 2

/-- `Y = ∑_{n ≥ 1} a_n(x) cos (n y)` on `ℍ`: the series converges on every test (absolutely) and is
`Tame`. Index `n` stands for the mode `n + 1`. -/
structure CosSeries (a : ℕ → C(ℝ, ℝ)) (Y : HField) : Prop where
  sum : ∀ φ : HTest, HasSum (fun n : ℕ =>
    ∫ z, a n (Real.log ‖z‖) * Real.cos (((n : ℝ) + 1) * z.arg) * φ z) (Y φ)
  tame : Tame (fun n => n) a

/-- `Y = ∑_{n ≥ 1} (a_n(x) cos (n y) + b_n(x) sin (n y))` on `ℂ`, also on tests which do not vanish
at `0`. -/
structure AngSeries (a : ℕ × Bool → C(ℝ, ℝ)) (Y : PlaneField) : Prop where
  sum : ∀ φ : PlaneTest, HasSum (fun i : ℕ × Bool =>
    ∫ z, a i (Real.log ‖z‖) * ang i z.arg * φ z) (Y φ)
  tame : Tame (fun i => i.1) a

/-! ## Sections and symmetries -/

/-- The law of the vertical section `{x} × (0, π)` of the strip, on `ℍ`: the semicircle of radius `e^x`. -/
def semiAt (x : ℝ) : Measure ℂ := QuantumZipper.foldedCircle 0 (Real.exp x)

/-- The section `{x} × ℝ/2πℤ` of the cylinder, on `ℂ`: the circle of radius `e^x`. -/
def circAt (x : ℝ) : Measure ℂ := QuantumZipper.circleUnif 0 (Real.exp x)

/-- The field `h(-z̄)` on `ℍ`; on the strip `y ↦ π - y`. -/
def flipFld (h : HField) : HField :=
  Classical.epsilon fun k => ∀ φ : HTest, k φ = h (asTest hWin fun z => φ (-star z))

end MoT.S03F3
