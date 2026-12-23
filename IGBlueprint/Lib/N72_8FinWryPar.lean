import IGBlueprint.Lib.N72_8FinWryAsm
import IGBlueprint.Lib.N72_8FinSlrDefs

/-!
# Node 72.8, `WallRay`: the open parts of `WallMeet`

* `DiskRay` (random, only the law `one p 0` of the pair after the collision; no past, no frame): in each small ball of the turns a field of the half-plane agrees with the field of the disk,
  and each wall runs along a listed ray of it, of the angle `0`, at each time in the ball.
* `ChartRay` (rays only, no cone): a listed ray of a field `g`, seen in a RANDOM chart which is independent of `g`, is a listed ray of the field `h` of the image. `Wry.rayMap` is the
  case of a fixed chart, for all fields `h` at once.
* `CarryStep`: `WallMeet` from the two. The past up to the collision is `ρ`, the ray of `DiskRay` is in `g`, the field of the frame is `h`, the chart is a function of the past.

`wallRay_of_parts`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Root)
open IGBlueprint.Lib.N72_4Fin (one dfl)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- **The walls run along listed rays of the angle `0`** in the field `h`, at each time at which they are in `B`; `W` is the driver of the disk. -/
def WallsRun (p : ConeProfile) (b : Steps) (z : ℕ → ℂ) (h : HField) (W : ℝ≥0 → ℝ) (s : Side) (B : Set ℂ) : Prop :=
  ∀ (Y : Curve) (Z : BankPair) (q : ℝ) (V : Chamber), Root p.K (p.r = p.a₀) (Lst.bar W) Y Z q V → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w ∈ B, (Z s).run t = pt w →
    ∃ i, ∃ τ ∈ Lv (dual p.K) 0 b (z i) h, Germ (fun r => value ((Z s).run r)) (Xr (dual p.K) 0 b (z i) h) t τ

/-- **The walls of the disk run along listed rays.** The field `dfl` of the side `s` is normalized so that the wall of `s` has the angle `0`. The law `P` has room for the values of the
field `y.2` outside of the ball. -/
def DiskRay : Prop := ∀ p, Fit p → ∀ (s : Side) (z₀ : ℂ) (r : ℝ), 0 < r → r < 1/2 → closedBall z₀ r ⊆ H →
  ∃ b : Steps, b.valid ∧ ∃ P : Measure (DiskPair × HField), IsProbabilityMeasure P ∧ P.map Prod.fst = one p 0 ∧ P.map Prod.snd ≪ b.law ∧
    (∀ᵐ y ∂P, restrictField (win (ball z₀ r)) y.2 = dfl p 0 y.1.2 s (win (ball z₀ r))) ∧
    ∀ z : ℕ → ℂ, denseList hWin z → ∀ᵐ y ∂P, AllGen y.1.1.W → Tendsto (Lst.bar y.1.1.W).tip atTop (𝓝 0) → WallsRun p b z y.2 y.1.1.W s (ball z₀ r)

/-- **A listed ray in a random chart, which is independent of the field of the ray, is a listed ray of the other field.** The chart `F x` goes from `D` to `V`; it is only used for `x ∈ E`.
Nothing is asked of the joint law of the two fields. -/
def ChartRay : Prop := ∀ k, flowing k → ∀ (θ θ₀ : ℝ) (b b₀ : Steps), b.valid → b₀.valid → ∀ z z₀ : ℕ → ℂ, denseList hWin z → denseList hWin z₀ →
  ∀ (Ω X : Type) [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Ω → X) (g h : Ω → HField),
    AEMeasurable ρ P → AEMeasurable g P → AEMeasurable h P → IndepFun ρ g P → P.map g ≪ b.law → P.map h ≪ b₀.law →
    ∀ (c : ℂ) (r : ℝ) (V : Window) (E : Set X) (F : X → ℂ → ℂ) (A : X → ℂ → ℝ), 0 < r → ball c r ⊆ H → points V ⊆ H → MeasurableSet E →
      (∀ w ∈ ball c r, Measurable fun x => F x w) →
      (∀ x ∈ E, DifferentiableOn ℂ (F x) (ball c r) ∧ InjOn (F x) (ball c r) ∧ MapsTo (F x) (ball c r) (points V) ∧ Lift (ball c r) (F x) (A x)) →
      (∀ᵐ ω ∂P, ρ ω ∈ E → restrictField (win (ball c r)) (g ω) =
        coordField (win (ball c r)) (F (ρ ω)) (A (ρ ω)) (chi k) (shift (h ω) ((θ₀ - θ) * chi k))) →
      ∀ᵐ ω ∂P, ρ ω ∈ E → ∀ i, ∀ τ ∈ Lv k θ b (z i) (g ω), Xr k θ b (z i) (g ω) τ ∈ ball c r →
        ∃ j, ∃ σ ∈ Lv k θ₀ b₀ (z₀ j) (h ω), Germ (fun t => F (ρ ω) (Xr k θ b (z i) (g ω) t)) (Xr k θ₀ b₀ (z₀ j) (h ω)) τ σ

/-- **From the disk after the collision to the frame.** -/
def CarryStep : Prop := DiskRay → ChartRay → WallMeet

/-- **`WallRay`** from its open parts. -/
theorem wallRay_of_parts (h42 : N72_2Fin.Open42_2L) (h1 : DiskRay) (h2 : ChartRay) (h3 : CarryStep) (h4 : InnerOpen) : WallRay :=
  wallRay_of h42 (h3 h1 h2) h4

end IGBlueprint.Lib.N72_8Fin
