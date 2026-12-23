import IGBlueprint.Lib.N14_4FinPrLaw

/-!
# Node 14.4, step 1: the last pair given the prefix, and the deletion of the last path

`hPair`: in a stack of at least three ordered paths the law of the last pair, given the earlier paths, is a.s. a bichord in the
pocket right of the last earlier path. `orderedLaw_init`: the law without the last path is the ordered law for the word with the
right weight at the origin raised by two; the only hypothesis is the first marginal of 14.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace IGBlueprint.Lib.N14_4FinPr
open IGBlueprint IGBlueprint.Lib.N14_4

variable {n : ℕ} {k : ℝ} {w : Word} {μ : Measure (Fin (n+3) → Curve)}

/-- **The hypothesis `hPair` of `N14_4.given_penultimate_of_prefix_bichord`.** -/
theorem hPair (hk : 0 < k) (hw : w.ordered) [IsFiniteMeasure μ] (h : OrderedLaw k w μ) :
    ∀ᵐ x ∂μ.map (prefixPaths n),
      let f := betweenChart (x (Fin.last n)) (alongRay .right)
      let v : Word := ⟨[], w.rechart f .right⟩
      let iL : Fin (n+3) := ⟨n+1, by omega⟩
      let iR : Fin (n+3) := ⟨n+2, by omega⟩
      BichordIn f k v ((condDistrib id (prefixPaths n) μ x).map (fun a => (a iL, a iR))) :=
  hPair_of_parts shoreL shoreR pairRd curveRd hk hw h

/-- **Deletion of the last path**, from the first marginal of 14.1. -/
theorem orderedLaw_init (hk : 0 < k) (hw : w.legal)
    (hMarg : ∀ (v : Word), v.legal → ∀ U f, StripChart f U (pt 0) pole →
      ∀ ν, BichordIn f k v ν → ν.map Prod.fst = chordIn f k (v.more 0 2)) (h : OrderedLaw k w μ) :
    OrderedLaw k (⟨w.left, (0, 2) :: w.right⟩ : Word) (μ.map Fin.init) := by
  have := h.1
  exact orderedLaw_init_of_penultimate h (given_penultimate_of_prefix_bichord hk hw h hMarg (hPair hk hw.1 h))

end IGBlueprint.Lib.N14_4FinPr
