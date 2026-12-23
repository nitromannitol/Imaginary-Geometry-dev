import IGBlueprint.Lib.N50_2FinZHst

/-!
# Node 50.2, step `LastStep`: the lower fields at the place of the target

`LowPair`: `LowStep` with one common index shift of the two rays (which the marks do not see), and also for the pair of the point `qV` and the field `v` of
the lower disk: a property `Θ` of this pair, which holds for the clean hosts of all lists, holds at the place of the target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (wls)

/-- **The fields of the lower disks at the place of the target, with the point of the first label.** -/
def LowPair : Prop := Inp → ∀ K, narrow K → ∀ u ∈ H, ∀ (Ψ : HField → Prop) (Θ : ℂ → HField → Prop), (∀ᵐ g ∂(criticalPair K).field K, Ψ g) →
  (∀ z L R, Rays K z L R → Cln K z L R fun d => Θ d.qV d.v) →
  ∀ z L R, Rays K z L R → Cln K z L R fun d => ∀ A B q L' R' a b, Mk (pnt d (plc d u) A B) q L' R' a b → Wo (dual K) (wls A B) →
    ∃ m : ℤ, let e := pnt d (plc d u) (A.addIndex m) (B.addIndex m)
      (∀ l : Lens, l.atWalls e.k (e.b.walls e.j) .left → l.scaled →
        Ψ (l.lowerField e.k e.u (e.b.actual e.k e.j)) ∧ l.lowerBlock e.u e.c = pairedFill e.K (l.lowerField e.k e.u (e.b.actual e.k e.j))) ∧
      Θ e.qV e.v

end IGBlueprint.Lib.N50_2Fin
