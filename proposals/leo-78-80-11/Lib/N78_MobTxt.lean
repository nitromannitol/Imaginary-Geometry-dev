import IGBlueprint.Lib.N78_MomTxt

/-!
# Node 78.1, `BankStep`: texts of a route (reviewer FM78b). Nothing is proved here but the trivial cut by `q`.

`BankStep` (`N78_MomTxt`) is cut by the parameter:

* `q ≤ 8/3`: the continuation never comes back to the seed line (`NoBankStep`), so `BankStep` is empty.
* `8/3 < q`: `BankHighStep`. It follows (`BankGlueStep`) from two statements which do not compare a ray of the field with a line of the slit:
  * `SlitRunsStep`: in the chart of the slit, the continuation is at its real points a piece of a line of the slit from a rational point, and such lines
    do not branch. This is `N78_Mom.ae_runs` and `ae_lines_apart` for the field of the slit, through the fibres of the seed line.
    The lines are `jline` (`Steps.line` with `jointGraph`), since the word of the slit is random.
  * `BankLineStep`: near a contact with the seed line, the rest of the boundary line is the image of a piece of a line of the slit from a rational
    point. This is the only hard statement: "the boundary line, after it touches the seed line, is a line of the field given the seed line".
    It says nothing about `contLine`.

`ContToBankStep` is the weaker text of `ContMergeStep` which needs no statement at the bank: the two curves agree up to the first contact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mob

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mom
open IGBlueprint.Lib.N79_1Cov (discOut)
open IGBlueprint.Lib.N79_1Nest (NoBranch)

/-- `Steps.line` with `jointGraph` in place of `graphPath`: the line of the data `b` from the real point `x`, measurable in the data. -/
def jline (b : Steps) (k x θ : ℝ) (h : HField) : Curve :=
  (jointGraph ((k, b.word k x θ), pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h)).map (translate (x : ℂ))

/-- Near the time `s` the curve `c` is a piece of a line of the data `b` from a rational point, stopped at its exit from a half disc. -/
def OnJLine (q : ℝ) (b : Steps) (g : HField) (c : Curve) (s : ℝ) : Prop :=
  ∃ (x' : ℚ) (r : ℝ), 0 < r ∧ (b.word q x' 0).ready ∧ ∃ x y : ℝ, 0 ≤ x ∧ x < s ∧ s < y ∧ y ≤ 1 ∧
    (c.part x y).subarc ((jline b q x' 0 g).through (discOut x' r))

/-- The continuation in the chart of the slit, before the chart is applied. -/
def slitChord (q : ℝ) (a : Arrival) : Curve := jline a.slitData q (a.port a.chosen) 0 a.unzipped

/-- **Open (small).** For `q ≤ 8/3` the continuation does not come back to the seed line. -/
def NoBankStep : Prop :=
  Always fun q _ _ L _ C a => q ≤ 8 / 3 → Goes a → ∀ t ∈ Ioo (0 : ℝ) 1, C.run t ∈ half → C.run t ∉ L.trace

/-- `BankStep` for `8/3 < q` only. -/
def BankHighStep : Prop :=
  Always fun q _ _ L X C a => 8 / 3 < q → Merged X L → Goes a → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
    (afterEnd X L).run s = C.run t → (afterEnd X L).run '' Icc 0 s = C.run '' Icc 0 t → C.run t ∈ half → C.run t ∈ L.trace →
      ∃ u ∈ Ioc s 1, ∃ v ∈ Ioc t 1, (afterEnd X L).run '' Icc s u = C.run '' Icc t v

/-- **Open (middle).** In the chart of the slit: at its real points the continuation runs along lines of the slit from rational points, and two such
lines do not branch. -/
def SlitRunsStep : Prop :=
  Always fun q _ _ _ _ _ a => Goes a →
    (∀ s ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, (slitChord q a).run s = realPt y → OnJLine q a.slitData a.unzipped (slitChord q a) s) ∧
    ∀ (x x' : ℚ) (S S' : Set Sph), ((jline a.slitData q x 0 a.unzipped).through S).Simple →
      ((jline a.slitData q x' 0 a.unzipped).through S').Simple →
        NoBranch ((jline a.slitData q x 0 a.unzipped).through S) ((jline a.slitData q x' 0 a.unzipped).through S')

/-- **Open (hard, the only one).** Near a contact with the seed line, the rest of the boundary line is the image of a piece of a line of the slit
from a rational point. The continuation `contLine` does not occur. -/
def BankLineStep : Prop :=
  Always fun q _ _ L X _ a => 8 / 3 < q → Merged X L → Goes a → ∀ s ∈ Ioo (0 : ℝ) 1,
    (afterEnd X L).run s ∈ half → (afterEnd X L).run s ∈ L.trace →
      ∃ (x' : ℚ) (r : ℝ), 0 < r ∧ (a.slitData.word q x' 0).ready ∧ ∃ x y : ℝ, 0 ≤ x ∧ x < s ∧ s < y ∧ y ≤ 1 ∧
        ((afterEnd X L).part x y).subarc (((jline a.slitData q x' 0 a.unzipped).through (discOut x' r)).map a.stem.hydroChart)

/-- **Open (middle, no probability).** The two statements give `BankHighStep`; `ShapeStep` gives that the continuation is simple. -/
def BankGlueStep : Prop := SlitRunsStep → BankLineStep → ShapeStep → BankHighStep

/-- **Open (small, no probability), only if the weaker text is accepted.** Without any statement at the bank: the rest of the boundary line and the
continuation agree up to the end or up to a contact of the boundary line with the seed line. -/
def ContToBankStep : Prop :=
  Always fun _ _ _ L X C a => Merged X L → Goes a → ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
    (afterEnd X L).run '' Icc 0 u = C.run '' Icc 0 v ∧ (u = 1 ∨ ((afterEnd X L).run u ∈ half ∧ (afterEnd X L).run u ∈ L.trace))

/-- `BankStep` from its two halves. -/
theorem bankStep_of (h1 : NoBankStep) (h2 : BankHighStep) : BankStep := by
  intro p hp j z hz
  filter_upwards [h1 p hp j z hz, h2 p hp j z hz] with h a1 a2 hM hG s hs t ht e he hH hL
  by_cases hq : p.q ≤ 8 / 3
  · exact absurd hL (a1 hq hG t ht hH)
  · exact a2 (not_le.1 hq) hM hG s hs t ht e he hH hL

end IGBlueprint.Lib.N78_Mob
