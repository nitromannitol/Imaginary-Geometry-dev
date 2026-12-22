import IGBlueprint.Lib.N22_1FinFlat
import IGBlueprint.Lib.N21_3FinNoise

/-!
# Node 22.1, uniqueness: vocabulary for laws of stopped rays

`PassiveUp e T`: the ray follows the separator equation up to `T`. `NoiseLaw p V S₀ T₀ P`: the
measure `P` on coded rays charges admissible rays stopped at the exit from `V`; the centre value
at every early time is distributed as Lebesgue measure, and its increments, stopped at the exit,
are those of a Brownian motion. `P` is an infinite measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

/-- The separator equation up to the time `T`. -/
def PassiveUp (e : PlaneRay) (T : ℝ) : Prop :=
  ∀ S ≤ T, (∀ᵐ v ∂(volume.restrict (Ioc S T)), 0 < Real.sin (e.X v / 2)) ∧
    IntegrableOn (fun v => (Real.sin (e.X v / 2))⁻¹) (Ioc S T) ∧
    ∀ t ∈ Icc S T, (e.U t + e.X t) - (e.U S + e.X S) = ∫ v in S..t, Real.cot (e.X v / 2)

/-- The time `a` stopped at the exit from `V`. -/
def cap (V : Window) (a : ℝ) (e : PlaneRay) : ℝ := min a (e.exitTime V)

/-- The record at the stopped time. -/
def capRec (V : Window) (a : ℝ) (e : PlaneRay) : ℝ × PlaneRay := (cap V a e, e.absolute (cap V a e))

/-- The centre value at the stopped time. -/
def capN (p : Seed) (V : Window) (a : ℝ) (e : PlaneRay) : ℝ := centerValue e p (cap V a e)

/-- The exponential of the stopped centre value between two times. -/
def capExp (p : Seed) (V : Window) (ξ a b : ℝ) (e : PlaneRay) : ℂ :=
  Complex.exp (Complex.I * (ξ * (capN p V b e - capN p V a e) : ℝ) +
    (ξ ^ 2 / 2 * (cap V b e - cap V a e) : ℝ))

structure NoiseLaw (p : Seed) (V : Window) (S₀ T₀ : ℝ) (P : Measure RayPath) : Prop where
  adm : ∀ᵐ s ∂P, Adm p V (rayDecode s)
  exit : ∀ᵐ s ∂P, S₀ ≤ (rayDecode s).exitTime V ∧ (rayDecode s).exitTime V ≤ T₀
  passive : ∀ᵐ s ∂P, PassiveUp (rayDecode s) ((rayDecode s).exitTime V)
  level : ∀ S ≤ S₀, P.map (fun s => centerValue (rayDecode s) p S) = volume
  noise : ∀ a b : ℝ, a ≤ b → ∀ (ξ : ℝ) (w : ℝ × PlaneRay → ℂ), Measurable w →
    (∃ C, ∀ y, ‖w y‖ ≤ C) → Integrable (fun s => w (capRec V a (rayDecode s))) P →
    ∫ s, w (capRec V a (rayDecode s)) * capExp p V ξ a b (rayDecode s) ∂P =
      ∫ s, w (capRec V a (rayDecode s)) ∂P

end IGBlueprint.Lib.N22_1Fin
