import IGBlueprint.S47TipsData
import IGBlueprint.HitPrograms
import IGBlueprint.Lib.N47_2FinDefs

/-!
# Node 47.3: the corrected statement

There is **one change**: in `retains` the conjunct `Z.Simple` is `Z.Nontrivial → Z.Simple`.

Reason: `Curve.Simple` is injectivity on `[0,1]`, so a constant curve is not simple. The program with one test and no last angle is allowed
when its test misses `0`. The new conjunct is the one of `Outward.works` in 42.1.

`Statement` is the corrected 47.3.

The steps (each a `def … : Prop` which stands alone): `MeasStep`, `RetainStep`, `EarlyStep`, `JoinStep`, `ContStep`, `LateStep`. The limit
and the assembly are theorems (`N47_3FinLim`, `N47_3FinBeg`, `N47_3FinMrg`, `N47_3FinAsm`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

export IGBlueprint.HitProgram (origin agrees limitAlong retains earlierTips)
export IGBlueprint (radialComparisons fromCenter tippedWords)

open IGBlueprint
export IGBlueprint (radialTarget interiorTarget interiorGraph)
export IGBlueprint (jointGraph targetBranch tipComparison comparisons)
export IGBlueprint.Outward (tipChord firstAt)
export IGBlueprint.Candidate (boundary cut represents comparison)
export IGBlueprint.Lib.N47_2Fin (Open35_3 Open42_2)

/-! ### The definitions -/

/-- **47.3**, with the one change in `retains`. -/
def Statement : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (E : Set Candidate)
    (A : Set HitProgram), 8 ≤ K → w.branching K → u ∈ H →
    D.forProfile w u → E.Countable → (∀ d ∈ E, d.valid K w) →
    A.Countable → (∀ p ∈ A, p.offered D) →
    comparisons K w u (radialComparisons K w u) ∧ tippedWords D K w u E A

/-! ### The steps

`Case` collects the hypotheses about one book, one word, one target and one program. -/

/-- The hypotheses of the node for one program. -/
structure Case (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (p : HitProgram) : Prop where
  hK : 8 ≤ K
  hw : w.branching K
  hu : u ∈ H
  hd : D.forProfile w u
  hp : p.offered D

/-- **Measurability**: the event that a word is available with its tip in an open set, and the path of the program there. -/
def MeasStep : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (p : HitProgram) (d : Candidate),
  Case D K w u p → d.valid K w →
    (∀ N : Set Sph, IsOpen N → NullMeasurableSet {g | d.available K w g ∧ d.tip K w u g ∈ N} (w.field K)) ∧
    AEMeasurable (fun g => p.path D K w u g d) ((w.field K).restrict {g | d.available K w g})

/-- **One candidate**: the program ends, its path is simple together with the slit, misses the target and keeps the heights (from 42.1). -/
def RetainStep : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (p : HitProgram) (d : Candidate),
  Case D K w u p → d.valid K w → ∀ᵐ g ∂w.field K, d.available K w g →
    retains p D K w u g d ∧ (p.path D K w u g d).trace ⊆ closure disc

/-- **One candidate, a strict program**: the stopped interior tips come before the old tip (from 42.2 for the longer word). -/
def EarlyStep : Prop := Open42_2 → ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (p : HitProgram) (d : Candidate),
  Case D K w u p → p.strict → d.valid K w → ∀ᵐ g ∂w.field K, d.available K w g → earlierTips p D K w u g d

/-- **Joining the ray of the target.** There is one positive time `a` on the ray from `u` such that every path from a late tip follows the ray up to
`a`, after an arbitrarily small beginning. -/
def JoinStep : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (p : HitProgram) (B : Set Candidate),
  Case D K w u p → B.Countable → (∀ d ∈ B, d.valid K w) → ∀ᵐ g ∂w.field K, ∃ a ∈ Ioo (0 : ℝ) 1,
    ∀ V ∈ 𝓝 (pt 0), ∃ N ∈ 𝓝 (pt 0), ∀ d ∈ B, d.available K w g → d.tip K w u g ∈ N →
      let Z := p.path D K w u g d
      let O := origin p K w u g
      ∃ s ∈ Ioo (0 : ℝ) 1, ∃ s' ∈ Ioo s 1, ∃ t ∈ Ioo 0 a,
        (Z.part 0 s).trace ∪ (O.part 0 t).trace ⊆ V ∧ Z.part s s' = O.part t a

/-- **Two candidates, one common piece.** If the paths of two candidates have a common piece before the first contact with the boundary and before
the first test, then they agree from there on. -/
def ContStep : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (p : HitProgram) (d d' : Candidate),
  Case D K w u p → d.valid K w → d'.valid K w → ∀ᵐ g ∂w.field K, d.available K w g → d'.available K w g →
    let Z := p.path D K w u g d
    let Z' := p.path D K w u g d'
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Ioo s 1, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ r' ∈ Ioo r 1,
      (Z.part 0 s').trace ∪ (Z'.part 0 r').trace ⊆ disc \ p.aim D 0 → Z.part s s' = Z'.part r r' → (Z.part s s').Nontrivial →
        Z.part s 1 = Z'.part r 1

/-- **Late tips exist** (from 35.3 and 47.2). -/
def LateStep : Prop := Open35_3 → N47_2Fin.Statement → ∀ (K : ℝ) (w : Word) (u : ℂ) (B : Set Candidate), 8 ≤ K →
  w.branching K → u ∈ H → comparisons K w u B → ∀ᵐ g ∂w.field K,
    ∀ N ∈ 𝓝 (pt 0), ∃ d ∈ B, d.available K w g ∧ d.tip K w u g ∈ N

end IGBlueprint.Lib.N47_3Fin
