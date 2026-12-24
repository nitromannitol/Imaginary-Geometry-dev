import IGBlueprint.Lib.N78_MzoFar
import IGBlueprint.Lib.N78_MzgWid
import IGBlueprint.Lib.N78_MwkTxt

/-!
# Node 78.1, `cx_mass`: `FarStep`, the open parts

Three statements about ONE line and its own mean, without a record and without a trial. `FarOff q g c θ O`: a univalent map `φ` of the half plane into the half plane off the line `c` has a wall
interval `(u, v)` with the argument `2πm` whose points have the property `O`, and a run `(s, t)` along `c`; then the values of `g` on the run are those of `FarVals`.

* `RayFarStep`: a seed line (any angle) which lands with gap zero at `y`, for the walls on the side of `y` where `0` is.
* `PathFarStep`: the boundary line `X`; `φ` avoids only the part of `X` after a time `t'` (this is the continuation `Cn`), and the run is on this part. All walls.
* `PoleFarStep`: a seed line of angle 0 which is joined with `X` and ends at the pole. All walls. Its proof may use `PathFarStep`.

The assembly is `N78_Mzo.farStep_of` (Lib/N78_Mzo).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzo
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mzd
open IGBlueprint.Lib.N78_Mva (Rec)

attribute [-instance] IGBlueprint.curveTopology

/-- The values of `g` on the runs along `c`, a line of angle `θ`, in all univalent maps into the half plane off `c`, seen from a wall whose points have the property `O`. -/
def FarOff (q : ℝ) (g : ℂ → ℝ) (c : Curve) (θ : ℝ) (O : ℝ → Prop) : Prop :=
  ∀ φ a, DifferentiableOn ℂ φ H → InjOn φ H → MapsTo φ H (H \ c.finiteTrace) → Lift H φ a →
    ∀ (s' t' : ℝ) (m : ℤ), s' < t' → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s' t') → OnWall φ a s' t' m → (∀ x ∈ Ioo s' t', O (φ x).re) →
      ∀ s t : ℝ, s < t → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) → FarVals q θ g φ a c s' t' m s t

/-- **Open** (law, one ray). A seed line which lands with gap zero. -/
def RayFarStep : Prop := ∀ (q : ℝ) (w : Word) (z : ℂ) (θ : ℝ), flowing q → w.legal → z ∈ H → ∀ g : Ray → ℂ → ℝ,
  Rec (w.field q) (seedLine q w z θ) (fun γ => (N62_2Fin.curveOf z γ).finiteTrace) g →
    ∀ᵐ h ∂w.field q, ∀ y : ℝ, GapLands z (seedLine q w z θ h) y →
      FarOff q (g (seedLine q w z θ h)) (N62_2Fin.curveOf z (seedLine q w z θ h)) θ fun x => (0 < y → x < y) ∧ (y < 0 → y < x)

/-- **Open** (law, the boundary line). The part of `X` after the time `t'`; the map `φ` may meet the part before `t'`. -/
def PathFarStep : Prop := ∀ (q : ℝ) (w : Word), flowing q → w.legal → ∀ g : Curve → ℂ → ℝ,
  Rec (w.field q) (graphPath q w) Curve.finiteTrace g →
    ∀ᵐ h ∂w.field q, ∀ t' ∈ Icc (0 : ℝ) 1, FarOff q (g (graphPath q w h)) ((graphPath q w h).part t' 1) 0 fun _ => True

/-- **Open** (law, one ray and the boundary line). A seed line of angle 0 which goes along `X` and ends at the pole. -/
def PoleFarStep : Prop := ∀ (q : ℝ) (w : Word) (z : ℂ), flowing q → w.legal → z ∈ H → ∀ g : Ray → ℂ → ℝ,
  Rec (w.field q) (seedLine q w z 0) (fun γ => (N62_2Fin.curveOf z γ).finiteTrace) g →
    ∀ᵐ h ∂w.field q, N78_Myu.Joined (graphPath q w h) (seedCurve q w z 0 h) → (seedCurve q w z 0 h).finish = pole →
      FarOff q (g (seedLine q w z 0 h)) (N62_2Fin.curveOf z (seedLine q w z 0 h)) 0 fun _ => True

end IGBlueprint.Lib.N78_Mzo
