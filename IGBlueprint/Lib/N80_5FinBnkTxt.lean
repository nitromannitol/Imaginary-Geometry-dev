import IGBlueprint.Lib.N80_5FinFix

/-!
# Node 80.5: the text of the bank lemma

A marked cut `J` whose stub is an initial part of the ray `e`. On both banks of the stub the mean outside `J` (`cutMean`: the mean of the cut, `c log |z|`, and the
remainder `twist`) and the prescription `extMean` of `e` at the time of `J` differ by a multiple of `r`, the same one at all heights off the two marks.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N80_5FinBnk

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N80_5FinFix
open scoped NNReal ENNReal Real Classical

/-- The force mark of the cut is the gap of the ray: at height `force` the coordinate `e.j` at the time of the cut reads the angle `v = w - X` of the
second mark of the ray (as `readsTip` for the driver). The heights of the edge are not the angles of the ray (the map between them is not linear), so the text is
not `force - driver = X`. If the two marks are the same point, the angle does not see on which side the second one lies: the last two clauses. -/
def ReadsForce (J : AnnularCut) (e : PlaneRay) : Prop :=
  Tendsto (fun w => value (e.j J.time (J.logPoint w))) (𝓝[J.openStrip] (J.force * Complex.I)) (𝓝 (cis (e.v J.time))) ∧
  (J.force = J.driver → e.X J.time = 0) ∧ (J.force = J.driver + fullTurn → e.X J.time = fullTurn)

/-- THE BANK LEMMA. The integer does not depend on the height `y`, nor on the slope `c`. -/
def BankLemma (p : PairParameters) : Prop :=
  ∀ (J : AnnularCut) (e : PlaneRay), J.marked → e.geometricTo J.time → J.stub = e.prefixTo J.time → ReadsForce J e →
    ∃ k : ℤ, ∀ (c y : ℝ), (∀ j : ℤ, y ≠ J.driver + fullTurn * j ∧ y ≠ J.force + fullTurn * j) →
      Tendsto (fun w : ℂ => cutMean p c J (value (J.logPoint w)) - e.extMean (p.seed c) J.time (value (J.logPoint w)))
        (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (-(p.r * k)))

/-- Corollary: some turn of the driver is the right lift, for all slopes. -/
def BankLift (p : PairParameters) : Prop :=
  ∀ (J : AnnularCut) (e : PlaneRay), J.marked → e.geometricTo J.time → J.stub = e.prefixTo J.time → ReadsForce J e →
    ∃ k : ℤ, ∀ c : ℝ, SameLift p c J (e.addIndex k)

end IGBlueprint.Lib.N80_5FinBnk

end
