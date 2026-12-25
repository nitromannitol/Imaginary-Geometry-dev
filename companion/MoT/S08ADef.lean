import MoT.Anc8Def

/-!
# Piece 8a, words: the closed curve of an excursion of the chord and its inside

The chord, its contact times `zeros a` and its excursions `ArcGap a T` (completed by the time `T`), with the
real end points `g.p`, `g.q`, are the words of `Anc8Def`. New here, for an excursion `g = (v₀, v₁)`:
* `g.loop = η[v₀, v₁] ∪ [p, q]`;
* `g.inside`: the bounded side of this closed curve, the open component cut off at the time `v₁`.
Text: `paper/parts/11-geometry.tex`, lines 9 to 25.
-/

set_option autoImplicit false
noncomputable section
open Set IGBlueprint
open scoped NNReal

namespace MoT.Anc8

/-- The closed curve `η[v₀, v₁] ∪ [p, q]` of an excursion. -/
def ArcGap.loop {a : Stage} {T : ℝ≥0} (g : ArcGap a T) : Set ℂ :=
  a.η '' Icc g.1.1 g.1.2 ∪ (fun x : ℝ => (x : ℂ)) '' Icc g.p g.q

/-- The bounded side of the closed curve of an excursion. -/
def ArcGap.inside {a : Stage} {T : ℝ≥0} (g : ArcGap a T) : Set ℂ := InteractingSLE.WangWu.jordanIn g.loop

end MoT.Anc8
