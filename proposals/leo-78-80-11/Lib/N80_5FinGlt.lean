import IGBlueprint.Lib.N80_5FinGltMrk

/-!
# Node 80.5: the right lift along a growth step

`BankTurn p`: the bank lemma (`N80_5FinBnk.BankLemma`) with its integer named: it is the integer of `OnLift` (`k = (U - Û) / 2π`).
The text with `∃ k` alone cannot compare two cuts.
`lift_zero`: on a separated cut `SameLift` gives the integer 0, for any gap of the ray.
`sameLift_growth`: `SameLift` goes from `I` to each cut `J` grown from `I` on one ray, if the gap of the ray reads the force mark of `J`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_5FinGlt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N80_5FinFix
open IGBlueprint.Lib.N80_5FinBnk (ReadsForce)
open IGBlueprint.Lib.N80_3Fin.Grw (strip_near)

/-- **The bank lemma with its integer.** The words of `N80_5FinBnk.BankLemma`, for the integer of the driver height in place of `∃ k`. -/
def BankTurn (p : PairParameters) : Prop :=
  ∀ (J : AnnularCut) (e : PlaneRay) (k : ℤ), J.marked → e.geometricTo J.time → J.stub = e.prefixTo J.time → ReadsForce J e → OnLift J e k →
    ∀ (c y : ℝ), (∀ j : ℤ, y ≠ J.driver + fullTurn * j ∧ y ≠ J.force + fullTurn * j) →
      Tendsto (fun w : ℂ => cutMean p c J (value (J.logPoint w)) - e.extMean (p.seed c) J.time (value (J.logPoint w)))
        (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (-(p.r * k)))

/-- The text with the integer contains the text of the bank lemma. -/
theorem bankLemma_of {p : PairParameters} (hB : BankTurn p) : N80_5FinBnk.BankLemma p := fun J e hJ he h2 hf => by
  obtain ⟨-, -, -, k, -, -, -, hk⟩ := setup hJ he h2
  exact ⟨k, hB J e k hJ he h2 hf hk⟩

/-- **The right lift has the integer 0**, whatever the gap of the ray is. -/
theorem lift_zero {p : PairParameters} (hp : p.good) (hB : BankTurn p) {c : ℝ} {J : AnnularCut} (hJ : J.marked) (hs : J.separated)
    {e : PlaneRay} (he : e.geometricTo J.time) (h : SameLift p c J e) : OnLift J e 0 := by
  obtain ⟨g, Θ, θ, k, h3, S, hθ, hk⟩ := setup hJ he h.1
  obtain ⟨X, hX, hR⟩ := mark_exists hs h3 S hθ
  obtain ⟨y, hy, hd⟩ := mark_free (p.seed c) hJ hs h3 S hθ (he.2.2.2 _ le_rfl).1 hX
  have h4 := hB J (withX e X) k hJ (withX_geo he (Ioo_subset_Icc_self hX)) h.1 hR hk c y hy
  have h5 := (h.2 y hy).add hd
  have := strip_near hJ.2.2.2.1 y
  have h6 : (0 : ℝ) + 0 = -(p.r * k) := tendsto_nhds_unique h5 (h4.congr fun w => by ring)
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have h7 : p.r * (k : ℝ) = 0 := by linarith
  have h8 : k = 0 := by exact_mod_cast (mul_eq_zero.1 h7).resolve_left hr.ne'
  rwa [h8] at hk

/-- A lift with the integer 0 is the right one, if the gap of the ray reads the force mark. -/
theorem sameLift_of {p : PairParameters} (hB : BankTurn p) {c : ℝ} {J : AnnularCut} (hJ : J.marked) {e : PlaneRay}
    (he : e.geometricTo J.time) (h2 : J.stub = e.prefixTo J.time) (hf : ReadsForce J e) (h : OnLift J e 0) : SameLift p c J e :=
  ⟨h2, fun y hy => by simpa using hB J e 0 hJ he h2 hf h c y hy⟩

/-- **LIFT ALONG A GROWTH STEP**: the right lift of `I` is the right lift of each cut grown from `I` along a line. -/
theorem sameLift_growth {p : PairParameters} (hp : p.good) (hB : BankTurn p) {c : ℝ} {I J : AnnularCut} (hI : I.marked) (hs : I.separated)
    {e : PlaneRay} (he : e.geometricTo J.time) (h2 : J.stub = e.prefixTo J.time) (hf : ReadsForce J e) {A : Curve} (hA : A.Simple)
    (hAs : A.start = I.start false) (hAt : A.trace ⊆ I.strip ∪ I.base) {s : ℝ} (hg : I.growthCut A s J) (h : SameLift p c I e) :
    SameLift p c J e :=
  sameLift_of hB hg.2.1 he h2 hf ((onLift_growth hI he h2 hA hAs hAt hg).1
    (lift_zero hp hB hI hs (N30_1PastGeometry.geometricTo_mono he hg.2.2.2.1.le) h))

/-- The same for `grownIn`. -/
theorem sameLift_grownIn {p : PairParameters} (hp : p.good) (hB : BankTurn p) {c : ℝ} {I J : AnnularCut} (hI : I.marked) (hs : I.separated)
    {e : PlaneRay} (he : e.geometricTo J.time) (h2 : J.stub = e.prefixTo J.time) (hf : ReadsForce J e) {h : Fld I.window} {s : ℝ}
    (hg : I.grownIn p h s J) (h1 : SameLift p c I e) : SameLift p c J e := by
  obtain ⟨A, hA, hg⟩ := hg
  exact sameLift_growth hp hB hI hs he h2 hf hA.1 hA.2.1 hA.2.2.2.1 hg h1

end IGBlueprint.Lib.N80_5FinGlt
