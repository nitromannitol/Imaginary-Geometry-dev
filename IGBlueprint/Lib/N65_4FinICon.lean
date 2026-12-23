import IGBlueprint.Lib.N65_4FinIWal
import IGBlueprint.Lib.N65_4FinIHld

/-!
# Node 65.4, `RideStep`: the contacts of the next level

`StageAt`: near the time `t`, at which it is the real point `y`, the curve `Y` is the image of one flow stage `X` around an inner time `r` of `X`. The sample `(w, X, G)` is in the
set `E`, its field is `g` in the chart `f`, the contact `v` is on the side `σ` of the root of the stage, it is no mark, and the reading there is above `-2`.

`ContactStep`: for the root words, at each contact of a bank with the reals whose lap number is positive (these are the contacts before the foot, `forwardMarks`) there is such
a stage, on the side `s'.opp`. The angle is `turnAngle s s'.opp m`: `m` whole turns. The set `E` is any Borel set of samples of full measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate)
open QuantumZipper (Hbar)

/-- Near the time `t` the curve `Y` is the image of the stage `X` around its inner time `r`. -/
structure StageAt (E : Set (Word × (Stage × HField))) (k φ : ℝ) (g : HField) (Y : Curve) (σ : Side) (t y : ℝ)
    (w : Word) (X : Stage) (G : HField) (f : ℂ → ℂ) (θ : ℂ → ℝ) (v r ε : ℝ) (κ : ℝ → ℝ) : Prop where
  self : (w, (X, G)) ∈ E
  plate : Plate f θ
  fld : G = coordField hWin f θ (chi k) (shift g (φ * chi k))
  /-- The chart is real near the contact. -/
  real : ∃ δ > 0, ∀ x ∈ Ioo (v - δ) (v + δ), (f (x : ℂ)).im = 0
  at_ : f (v : ℂ) = (y : ℂ)
  side : v ∈ σ.ray
  free : v ∉ w.marks
  read : -2 < w.cum σ |v|
  time : r ∈ Ioo (0 : ℝ) 1
  run : X.path.run r = realPt v
  pos : 0 < ε
  cont : ContinuousOn κ (Icc (t - ε) (t + ε))
  mono : StrictMonoOn κ (Icc (t - ε) (t + ε))
  mid : κ t = r
  maps : MapsTo κ (Icc (t - ε) (t + ε)) (Icc 0 1)
  clk : ∀ x ∈ Icc (t - ε) (t + ε), ∃ z ∈ Hbar, X.path.run (κ x) = pt z ∧ Y.run x = pt (f z)

/-- **The contacts of the next level are inner times of flow stages.** `x` is a time of the lift `joined d s`, `t` the time of its image. -/
def ContactStep : Prop := ∀ K : ℝ, narrow K → ∀ E : Set (Word × (Stage × HField)), MeasurableSet E →
  (∀ w : Word, w.ready → ∀ᵐ p ∂coupled (dual K) w, (w, p) ∈ E) → ∀ s' : Side, ∀ᵐ h ∂(s'.rootWord K).field K,
    let d := fusedAt K (s'.rootWord K) h Complex.I
    ∀ s : Side, ∀ x ∈ Ioo (0 : ℝ) 1, 0 < lapOf (s'.toRight ((joined d s).run x)) →
      ∀ t ∈ Ioo (0 : ℝ) 1, (parentArm d s).part 0 t = ((joined d s).part 0 x).map (coverOut Complex.I) → ∀ y : ℝ, (parentArm d s).run t = realPt y →
        ∃ (m : ℕ) (w : Word) (X : Stage) (G : HField) (f : ℂ → ℂ) (θ : ℂ → ℝ) (v r ε : ℝ) (κ : ℝ → ℝ),
          StageAt E (dual K) (turnAngle s s'.opp m) (centeredOut (dual K) h) (parentArm d s) s'.opp t y w X G f θ v r ε κ

end IGBlueprint.Lib.N65_4Fin
