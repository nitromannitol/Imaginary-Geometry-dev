import IGBlueprint.Lib.N78_MokTxt

/-!
# Node 78.1, one cut: the two parts of `JoinStep`

* `GlueStep` (topology, no probability): good pieces in the complete chambers and a good rest in a last chamber are the pieces of one ordered partner
  of the held line; every ordered partner passes the chambers one after the other, and its part before the last chamber is determined by its pieces.
* `ChordStep` (probability, no gluing): in each complete chamber the chordal line of the word is a good piece, and in some last chamber the chordal
  line of a terminal word up to the edge is a good rest, almost surely.

`N78_MokJon` proves `JoinStep` from the two.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mok
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib

attribute [-instance] IGBlueprint.curveTopology

/-- What an ordered partner does in one chamber: a simple path from the entrance in the closed chamber, in the open chamber at a dense set of times,
which misses the copies of the two starts and (for the first line, `s = false`) the part of the left edge which `AnnularCut.ordered` forbids. -/
structure Inner (I : AnnularCut) (s : Bool) (D : Chamber) (c : Curve) : Prop where
  simple : c.Simple
  start : c.start = D.enter
  inside : c.trace ⊆ closure D.U
  dense : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, c.run t ∈ D.U
  off : ∀ (j : ℤ) (e : Bool), pt (deck j (value (I.start e))) ∉ c.openTrace
  base : s = false → Disjoint (c.trace \ {I.start false}) (pt '' ((fun y : ℝ => y * Complex.I) '' Icc (I.force - fullTurn) I.force))

/-- A good piece in a complete chamber. -/
def GoodPiece (I : AnnularCut) (s : Bool) (D : Chamber) (c : Curve) : Prop := Inner I s D c ∧ c.finish = D.leave

/-- A good rest in a last chamber: it stops at its first point of the far edge, which is not an end of the two banks. -/
def GoodRest (I : AnnularCut) (A : Curve) (s : Bool) (D : Chamber) (r : Curve) : Prop :=
  Inner I s D r ∧ r.finish ∈ I.oneEdge ∧ r.firstTime I.oneEdge = 1 ∧ r.finish ∉ (I.pieces A s).1.trace ∪ (I.pieces A s).2.trace

/-- **Open** (topology). -/
def GlueStep : Prop := ∀ I : AnnularCut, I.marked → I.separated → ∀ (A X : Curve) (s : Bool), I.crossing (if s then (A, X) else (X, A)) →
  ∀ D₀ ∈ I.disks A s, (closure D₀.U ∩ I.oneEdge).Nonempty →
    (∀ c : full I A s → Curve, (∀ D, GoodPiece I s D.1 (c D)) → ∀ r : Curve, GoodRest I A s D₀ r →
      ∃ B : Curve, I.ordered (if s then (A, B) else (B, A)) ∧ (∀ D, D.1.piece B = c D) ∧ B.after (B.through {D₀.enter}) = r) ∧
    (∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) →
      ∀ D ∈ full I A s, ∀ C ∈ full I A s, D ≠ C → D.prior C B ∨ C.prior D B) ∧
    ∀ B B' : Curve, I.ordered (if s then (A, B) else (B, A)) → I.ordered (if s then (A, B') else (B', A)) →
      (∀ D ∈ full I A s, D.piece B = D.piece B') → B.through {D₀.enter} = B'.through {D₀.enter}

/-- **Open** (probability). -/
def ChordStep : Prop := ∀ (p : PairParameters), p.good → ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p →
  ∀ (A X : Curve) (s : Bool), I.crossing (if s then (A, X) else (X, A)) → (∃ D ∈ I.disks A s, (closure D.U ∩ I.oneEdge).Nonempty) →
    (∀ D ∈ full I A s, (I.word p s A D).ordered ∧ ∀ᵐ c ∂inChart D.chart (chordal p.q (I.word p s A D)), GoodPiece I s D c) ∧
    ∃ D₀ ∈ I.disks A s, (closure D₀.U ∩ I.oneEdge).Nonempty ∧ ∃ w : Word, I.terminalWord p s A D₀ w ∧
      ∀ᵐ r ∂(inChart D₀.chart (chordal p.q w)).map (fun B => B.through I.oneEdge), GoodRest I A s D₀ r

end IGBlueprint.Lib.N78_Mok
