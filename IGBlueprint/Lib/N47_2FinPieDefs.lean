import IGBlueprint.Lib.N47_2FinDefs

/-!
# Node 47.2: `PieceStep` with a fresh start

`PieceFresh` is `PieceStep` with one more clause: the ray has not met the piece of the walk before the time at which it starts to follow it.
`PieceStep` follows by dropping the clause (`pieceStep_of_fresh`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint

/-- **The interior pieces of the two walks are pieces of the rays of the original field**, which the rays have not met before. -/
def PieceFresh : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (z : ℕ → ℂ) (d : Candidate), 4 < K → w.branching K → u ∈ H →
  denseList hWin z → d.valid K w → ∀ᵐ g ∂w.field K, d.available K w g →
    ∀ s : Side, ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo p 1, ((d.banks K w u g s).part p q).trace ⊆ disc →
      ∃ i n, ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1,
        ((Ray.geometry hWin (z i) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) n).map
          (roundOut u)).part r t = (d.banks K w u g s).part p q ∧
        ∀ y ∈ Ico (0 : ℝ) r,
          ((Ray.geometry hWin (z i) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) n).map
            (roundOut u)).run y ∉ ((d.banks K w u g s).part p q).trace

theorem pieceStep_of_fresh (h : PieceFresh) : PieceStep := by
  intro K w u z d hK hw hu hz hd
  filter_upwards [h K w u z d hK hw hu hz hd] with g hg ha s p hp q hq hs
  obtain ⟨i, n, r, hr, t, ht, h1, -⟩ := hg ha s p hp q hq hs
  exact ⟨i, n, r, hr, t, ht, h1⟩

end IGBlueprint.Lib.N47_2Fin
