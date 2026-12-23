import IGBlueprint.Lib.N38_1Fin

/-!
# Node 38.2: the steps

`Free ε g N c`: the curve `c` has no double visit at the scale `ε` at the image under `g` of a point of the real set `N`.
`Level K ε m`: each filling chord in a chart has made `m` movements of size `ε / 32`, or it is free of a given null set.

* `LandStep`: the arc at the cut point `-1` does not land in a given null set (61.1 for the arc).
* `PullStep`: a real null set is null in the chart of a side of the arc (Schwarz reflection).
* `PartStep`: `N38_1Fin.cut_data` with the end of the arc and the sides as components.
* `CutOf`: from level `m` to level `m + 1` at the cut point `-1`.
* `FreeStep`: the induction on the level.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_1Fin (parts)
open IGBlueprint.Lib.N17_2Moves (Moves)
open IGBlueprint.Lib.N19_3Fin (Nice arcLaw)
open IGBlueprint.Lib.N38_1Fin (Vis Cell Fits)

attribute [-instance] curveTopology

/-- No double visit at the scale `ε` in the real set `N`, seen through `g`. -/
def Free (ε : ℝ) (g : SphereMap) (N : Set ℝ) (c : Curve) : Prop := ∀ x ∈ N, ¬ Vis c ε 2 (g (realPt x))

/-- **The arc does not land in a given null set.** -/
def LandStep : Prop := ∀ K, 8 ≤ K → ∀ w : Word, w.filling K → w.nonneg → ∀ N : Set ℝ, volume N = 0 →
  ∀ᵐ a ∂arcLaw K w, ∀ y ∈ N, a.finish ≠ realPt y

/-- **A real null set is null in the chart of a side of the arc.** -/
def PullStep : Prop := ∀ (a : Curve) (y : ℝ) (h : SphereMap) (V : Region) (p q : Sph), StripChart h V p q →
  IsComp (half \ a.trace) V → (∀ x, realPt x ∈ a.trace → x = 0 ∨ x = y) → ∀ N : Set ℝ, volume N = 0 →
    volume {t : ℝ | ∃ x ∈ N, h (realPt t) = realPt x} = 0

/-- **The cut at `-1`, with the end of the arc and its sides.** -/
def PartStep : Prop := ∀ K, 8 ≤ K → ∀ w : Word, w.filling K → w.nonneg → ∃ κ : Kernel Curve (Curve × Curve),
  IsMarkovKernel κ ∧ IsProbabilityMeasure (arcLaw K w) ∧
  (arcLaw K w ⊗ₘ κ).map Prod.snd = (chordal K w).map parts ∧
  ∀ᵐ a ∂arcLaw K w, ∃ (y : ℝ) (h h' : SphereMap) (V V' : Region) (u u' : Word), Cell K a y h h' V V' u u' ∧
    a.finish = realPt y ∧ IsComp (half \ a.trace) V ∧ IsComp (half \ a.trace) V' ∧
    κ a = (chordIn h K u).prod (chordIn h' K u') ∧ ∀ᵐ z ∂κ a, Fits a V V' z.1 z.2

/-- The refinement has reached the level `m`. -/
def Level (K ε : ℝ) (m : ℕ) : Prop := ∀ w : Word, w.filling K → w.nonneg → ∀ g, Nice g → ∀ N : Set ℝ, volume N = 0 →
  ∀ᵐ c ∂inChart g (chordal K w), Moves c (ε / 32) m ∨ Free ε g N c

/-- **The refinement at the cut point `-1`.** -/
def CutStep : Prop := ∀ K, 8 ≤ K → ∀ ε > 0, ∀ m, Level K ε m → ∀ w : Word, w.filling K → w.nonneg →
  ∀ g, Nice g → ε / 32 ≤ sdist (g (realPt (-1))) (g (pt 0)) → ε / 32 ≤ sdist (g (realPt (-1))) (g pole) →
    ∀ N : Set ℝ, volume N = 0 → ∀ᵐ c ∂inChart g (chordal K w), Moves c (ε / 32) (m + 1) ∨ Free ε g N c

/-- The refinement from the landing, the null sets and the cut. -/
def CutOf : Prop := LandStep → PullStep → PartStep → CutStep

/-- **No double visits at any scale.** -/
def FreeStep : Prop := CutStep → ∀ K, 8 ≤ K → ∀ w : Word, w.filling K → w.nonneg → ∀ N : Set ℝ, volume N = 0 →
  ∀ ε > 0, ∀ᵐ c ∂chordal K w, Free ε id N c

end IGBlueprint.Lib.N38_2Fin
