import IGBlueprint.Lib.N78_MzoFar

/-!
# Node 78.1, `WalkStep`: how `FarStep` is used

`LineStep` and the ties of `RecValued` do not determine the integers on the edge of the last chamber: if the boundary line `X` touches no wall, `Cn` runs to infinity, both ends of the piece
`L ∪ Cn` of the edge are at the point infinity of the lens, and there no tie speaks. The integers come from `N78_Mzo.FarStep` (one field, no trial): a chart with an inner wall interval and, somewhere
else, a run along one of the three lines has on the run the value which is determined by the integer of the wall and by the order of the two intervals. `FarTie` collects this for one line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzh
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Myz IGBlueprint.Lib.N78_Mzb
open IGBlueprint.Lib.N78_Mzd

attribute [-instance] IGBlueprint.curveTopology

/-- The values on a run along the line `c` of angle `θ`, from the integer `m` of a wall interval `(u, v)` of the same chart, whose points have the property `O`. The run may touch the wall. -/
def FarTie (q : ℝ) (T : Set ℂ) (g : ℂ → ℝ) (c : Curve) (θ : ℝ) (O : ℝ → Prop) : Prop :=
  ∀ φ a, IsChart T φ a → ∀ u v s t : ℝ, u < v → s < t → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo u v) →
    ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) → ∀ m : ℤ, OnWall φ a u v m → (∀ x ∈ Ioo u v, O (φ x).re) → ∀ τ, Along φ c τ s t →
      (StrictMonoOn τ (Ioo s t) →
        (v ≤ s → HasVal q g φ a s t (-lam q - θ * chi q - 2 * π * chi q * (m : ℝ))) ∧
        (t ≤ u → HasVal q g φ a s t (-lam q - θ * chi q - 2 * π * chi q * ((m : ℝ) - 1)))) ∧
      (StrictAntiOn τ (Ioo s t) →
        (v ≤ s → HasVal q g φ a s t (lam q - θ * chi q - 2 * π * chi q * ((m : ℝ) + 1))) ∧
        (t ≤ u → HasVal q g φ a s t (lam q - θ * chi q - 2 * π * chi q * (m : ℝ))))

/-- `FarVals` for all charts is `FarTie`. -/
theorem farTie_of {q θ : ℝ} {T : Set ℂ} {g : ℂ → ℝ} {c : Curve} {O : ℝ → Prop}
    (h : ∀ φ a, IsChart T φ a → ∀ (u v : ℝ) (m : ℤ), u < v → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo u v) → OnWall φ a u v m →
      (∀ x ∈ Ioo u v, O (φ x).re) → ∀ s t : ℝ, s < t → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) → N78_Mzo.FarVals q θ g φ a c u v m s t) :
    FarTie q T g c θ O :=
  fun φ a hc u v s t huv hst h1 h2 m hm hO τ hτ => h φ a hc u v m huv h1 hm hO s t hst h2 τ hτ

end IGBlueprint.Lib.N78_Mzh
