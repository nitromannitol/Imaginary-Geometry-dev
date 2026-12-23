import IGBlueprint.Lib.N77_3FinDefs

/-!
# Node 77.3: the corrected statement

`Corrected` is 77.3 with the following changes; the first clause is unchanged.

* **Second clause** (`SecondFix`, in `N77_3FinDefs`): one hypothesis more, `tipFull`. As typed the ribbon may be a
  cusp or a thin sector at both tips. The middle path leaves such a ribbon at once, the reference chord does not,
  so the two laws are not equivalent (`second_false`). With `tipFull` the inner part is open and contains a full
  neighbourhood of both tips in the remaining domain, and its free flanks belong to the retained paths.
* **Third clause** (`thirdClause`, in `N77_3FinDefs`). As typed `I` is open in the sphere, and then no path lands in it
  for the first time (`third`): the clause is empty. The corrected clause differs in six points.
  1. `I` is relatively open in the frontier of the outer region, and the receiving set `U` is closed and misses it.
  2. The path is the chord *up to its first contact with `U`*, and the point of contact is any point of `I`. The
     typed clause fixes this point; this has probability zero unless the total weights are at least `avoid q`.
  3. The words are `ready`, and the common partial sums on the shared flanks are larger than `crit q`. The typed
     clause asks for `legal` words, which excludes the partial sum `-2` on the receiving side, that is every merger.
  4. The data agree on the bank `s` for the points `s.sign * r` of this bank only. The typed clause compares the
     sums of both sides at every point.
  5. `endsFull`: the inner part is open and contains a full neighbourhood of both ends in the outer part, and the
     model is the image of a simple chord of the half-plane, so that it uses the two marked accesses.
  6. The second chord runs in a chart `f` of a larger region `G` in which the ribbon sits (`Ribbon.sitsIn`), and the sums are
     compared at points with the same access. The case `G = B.outer`, `f = B.chart` is `ThirdFix` (`fix_of_wide`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint

/-- A path from the entry inside the ribbon which stops at its first contact with `U`, at a point of `I`. -/
def lands (B : Ribbon) (U I : Region) (A : Curve) : Prop :=
  A.start = B.entry ∧ A.openTrace ⊆ B.inner ∪ B.endFlanks ∧ trueLanding U I A

/-- The chord of the word `z` in the outer part up to its first contact with `U`, on the paths which land in `I`. -/
def landed (q : ℝ) (B : Ribbon) (U I : Region) (z : Word) : Measure Curve :=
  ((inChart B.chart (chordal q z)).map fun A => A.through U).restrict {A | lands B U I A}

/-- The corrected third clause in one chart. -/
def ThirdFix (q : ℝ) : Prop :=
  ∀ (B : Ribbon) (U I : Region) (w v : Word),
    B.valid → endsFull B → w.ready → v.ready →
    IsClosed U → Disjoint U B.outer → (∃ O, IsOpen O ∧ I = O ∩ frontier B.outer) → trueLanding U I B.model →
    (∀ (s : Side) (r : ℝ), 0 ≤ r → B.chart (realPt (s.sign * r)) ∈ B.endFlanks →
      crit q < w.cum s r ∧ w.cum s r = v.cum s r) →
    supportAt (landed q B U I w) B.model ∧ Equivalent (landed q B U I w) (landed q B U I v)

/-- **Node 77.3, corrected.** -/
def Corrected : Prop :=
  ∀ q l r : ℝ, q ∈ Ioo 0 4 → -2 < l → -2 < r → First q l r ∧ SecondFix q l r ∧ thirdClause q

end IGBlueprint.Lib.N77_3Fin
