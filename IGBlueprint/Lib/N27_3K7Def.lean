import IGBlueprint.Lib.N27_3FinPairDef
import IGBlueprint.Lib.N28_2FinFine

/-!
# Node 27.3, piece K7: two rays cut at one point, and the codes of their futures

`cutT`: the first exit from a rational disc after a rational time, or the exit from the window. `Cuts`: both rays
are cut at the same point, and their pasts are the same set in a rational disc around this point. `Codes`: the
futures of the two rays then have the same codes in small rational neighbourhoods of every short arc of the first
ray. The probabilistic half of `persist_proper` shows `Codes` almost surely, the geometric half goes from `Codes`
to `Passage.matchedOut`. This file is not changed any more.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K7

open IGBlueprint IGBlueprint.Lib.N27_3Fin

/-- The window with number `n` for a ray from `z`. -/
def lev (U : Window) (z : ℂ) (n : ℕ) : Window := exhauster (around U z) n

/-- The first exit of the ray from `z` from the disc `rb b` after the time `q`, or the exit from `V`. -/
def cutT (V : Window) (z : ℂ) (b : ℚ × ℚ × ℚ) (q : ℚ) (e : PlaneRay) : ℝ :=
  min (sInf {t | (q : ℝ) ≤ t ∧ e.η t + z ∉ rb b}) (e.exitTime V)

/-- The curve of the ray from `z` in the plane. -/
def crv (z : ℂ) (e : PlaneRay) (t : ℝ) : ℂ := e.η t + z

/-- **Two rays cut at one point.** The two pasts are the same set in the disc `rb d` around this point. -/
structure Cuts (U : Window) (z : Fin 2 → ℂ) (n : ℕ) (b d : ℚ × ℚ × ℚ) (q : Fin 2 → ℚ) (e : Fin 2 → PlaneRay)
    (T : Fin 2 → ℝ) : Prop where
  time : ∀ i, T i = cutT (lev U (z i) n) (z i) b (q i) (e i)
  sub : rb b ⊆ rb d
  win : ∀ i w, w + z i ∈ closure (rb d) → w ∈ points (lev U (z i) n)
  lt : ∀ i, T i < (e i).exitTime (lev U (z i) n)
  new : ∀ i, ∀ u < T i, (e i).η u ≠ (e i).η (T i)
  tip : crv (z 0) (e 0) (T 0) = crv (z 1) (e 1) (T 1)
  mem : crv (z 0) (e 0) (T 0) ∈ rb d
  start : ∀ i, z i ∉ rb d
  same : (fun w => w + z 0) '' (e 0).trace (T 0) ∩ rb d = (fun w => w + z 1) '' (e 1).trace (T 1) ∩ rb d

/-- **The futures have the same codes** in small neighbourhoods of the arcs of the first ray. -/
def Codes (U : Window) (z : Fin 2 → ℂ) (γ : Fin 2 → Ray) : Prop :=
  ∀ (n : ℕ) (b d : ℚ × ℚ × ℚ) (q : Fin 2 → ℚ) (T : Fin 2 → ℝ), Cuts U z n b d q (fun i => γ i n) T →
    ∀ r > T 0, (∀ t ∈ Ioc (T 0) r, crv (z 0) (γ 0 n) t ∈ rb d \ (fun w => w + z 0) '' (γ 0 n).trace (T 0)) →
      ∃ ε > 0, ∀ Q : Rat3, crv (z 0) (γ 0 n) '' Icc (T 0) r ⊆ points (Bq Q) →
        points (Bq Q) ⊆ thickening ε (crv (z 0) (γ 0 n) '' Icc (T 0) r) →
          cod (crv (z 0) (γ 0 n)) (T 0) (points (Bq Q)) = cod (crv (z 1) (γ 1 n)) (T 1) (points (Bq Q))

end IGBlueprint.Lib.N27_3K7
