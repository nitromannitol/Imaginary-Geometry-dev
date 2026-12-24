import IGBlueprint.WallArrival

/-! IG IV, P4, Theorem 1.7, the clause with a boundary arc in place of the second line, for a line from an interior
point.  It is stated at the germ of node 27.6: at a landing on the wall, in the sector on a side `e` chosen by the
caller.  A consequence of node 27.6.

With `Δ = e.sign * d` for the wall gap `d`: the landing forces `Δ` into the range of the theorem; if the line would
cross (`Δ < 0`) or merge (`Δ = 0`) it stops there; if it bounces (`Δ > 0`) a continuation germ exists in that sector,
a function of the reflected field.

Not said here: which of the two sectors is the forward one, and anything about the line beyond the germ.  No
continued ray is defined. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.P4Bdy

/-- The clause at every landing of the ray `γ` on the wall, in the sector on the side `e`; `ν` is the law of the
field given the ray. -/
def ClauseAt (W : WallCollar) (p : Seed) (e : Side) {U : Window} (γ : Ray) (ν : Measure (Fld U)) : Prop :=
  ∀ j x, W.lands U p γ j x →
    let a := W.arm U p γ j
    (∃ d, a.wallGap p.q x W.value e d) ∧
    (∃ S α, W.sector U p γ j x e S α) ∧
    ∀ d, a.wallGap p.q x W.value e d →
      let Δ := e.sign*d
      let w := Word.one e.opp 0 (Δ/lam p.q-2)
      Δ ∈ Ioo (-π*p.σ) (2*lam p.q-π*p.σ) ∧
      (Δ ≤ 0 → ¬w.ready) ∧
      (0 < Δ → w.legal ∧ ∀ S α, W.sector U p γ j x e S α →
        uniqueLocalGraph p.q w (ν.map (W.reflectedField p d e S α)))

/-- P4, the boundary clause of Theorem 1.7 for the ray of the seed `p`. -/
theorem boundary_clause (p : Seed) (U : Window) (m : ℂ → ℝ) (W : WallCollar) (e : Side)
    (hp : p.good) (hk : p.q < 4) (hu : properData U m) (hw : W.good p U m) :
    Conditional (maximal p U m) Prod.fst Prod.snd (ClauseAt W p e) := by
  obtain ⟨K, hK, h⟩ := IGBlueprint.n27_6 p U m W hp hk hu hw
  exact ⟨K, hK, h.mono fun _ hγ j x hl => hγ j x hl e⟩

end IGBlueprint.Lib.P4Bdy
