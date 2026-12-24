import IGBlueprint.Lib.N80_5FinGlt
import IGBlueprint.Lib.N80_5FinBnk

/-!
# Node 80.5, with no open hypothesis

`bankTurn`: the bank lemma with its integer, from `N80_5FinBnk.bank_core`. `sameLift_step`, `sameLift_in`: the right lift along a growth step.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_5FinGlt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N80_5FinFix
open IGBlueprint.Lib.N80_5FinBnk (ReadsForce)

/-- **The bank lemma with its integer.** -/
theorem bankTurn {p : PairParameters} (hp : p.good) : BankTurn p := fun J e k hJ he h2 hf hk c y hy => by
  obtain ⟨n, hn, h⟩ := N80_5FinBnk.bank_core hp hJ he h2 hf
  have hn' : OnLift J e n := hn
  rw [onLift_unique hJ.2.2.2.1 hk hn']
  exact h c y hy

/-- **LIFT ALONG A GROWTH STEP**: the right lift of `I` is the right lift of each cut grown from `I` along a line. -/
theorem sameLift_step {p : PairParameters} (hp : p.good) {c : ℝ} {I J : AnnularCut} (hI : I.marked) (hs : I.separated)
    {e : PlaneRay} (he : e.geometricTo J.time) (h2 : J.stub = e.prefixTo J.time) (hf : ReadsForce J e) {A : Curve} (hA : A.Simple)
    (hAs : A.start = I.start false) (hAt : A.trace ⊆ I.strip ∪ I.base) {s : ℝ} (hg : I.growthCut A s J) (h : SameLift p c I e) :
    SameLift p c J e :=
  sameLift_growth hp (bankTurn hp) hI hs he h2 hf hA hAs hAt hg h

/-- The same for `grownIn`. -/
theorem sameLift_in {p : PairParameters} (hp : p.good) {c : ℝ} {I J : AnnularCut} (hI : I.marked) (hs : I.separated)
    {e : PlaneRay} (he : e.geometricTo J.time) (h2 : J.stub = e.prefixTo J.time) (hf : ReadsForce J e) {h : Fld I.window} {s : ℝ}
    (hg : I.grownIn p h s J) (h1 : SameLift p c I e) : SameLift p c J e :=
  sameLift_grownIn hp (bankTurn hp) hI hs he h2 hf hg h1

end IGBlueprint.Lib.N80_5FinGlt
