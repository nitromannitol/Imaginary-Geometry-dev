import IGBlueprint.Lib.N69_4FinDefs

/-!
# Node 69.4: the steps

`J` is a journey with the clauses of 69.2, `src` the source of its first copy (the seam), `X` the lifted radial path.

* `SideStep` (almost sure): the upper bank does not touch the genuine boundary before a common point of the lower stem and its translate which is a contact.
* `TailStep` (almost sure): **69.3 for the part after the seam.** Every list of tests which may be pending at the seam has a path from the seam to the
  opening, which is made of the runs in the copies, with the junctions of 69.3; and the two banks are such paths. The part before the seam does not occur, so this
  does not depend on 69.1. It is stronger than the typed 69.3, which says nothing about the part before the seam and hence about the pending list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib

/-- The lower stem. -/
abbrev stem (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Curve := (geometricBanks K w u g .right).through (frontier half \ {pt 0})

/-- **The upper bank before a common point of two consecutive lower stems is inside the half-plane.** -/
def SideStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K,
  ∀ y ∈ (geometricBanks K w u g).contacts ∩ half, y ∈ (stem K w u g).trace ∩ ((stem K w u g).map (coverShift 1)).trace →
    beforeGenuine (geometricBanks K w u g .left) y

section Tail

variable (J : SlitJourney) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField)

/-- The source of the copy `i`. -/
abbrev src (i : Fin (J.letter.natAbs+1)) : Sph := (J.copies i).source

/-- The seam. -/
abbrev seam : Sph := src J ⟨0, Nat.zero_lt_succ _⟩

/-- The path `T` passes from the source to the closing of the copy `i` as the program `q` in this copy. -/
def Pass (T : Curve) (i : Fin (J.letter.natAbs+1)) (q : HitProgram) : Prop :=
  T.precedes (src J i) (J.copies i).closing ∧ (run (J.copies i) D K u q g).state.done = true ∧
    (out (J.copies i) D K u q g).start = src J i ∧ (out (J.copies i) D K u q g).finish = (J.copies i).closing ∧
    out (J.copies i) D K u q g = T.between (src J i) (J.copies i).closing

/-- The junction of 69.3 of the program `q` in the copy `i` and the program `q'` in the copy `j`. -/
def Cross (i j : Fin (J.letter.natAbs+1)) (q q' : HitProgram) : Prop :=
  let k := dual K
  let θ := q'.first - π
  let h := (θ + π/2)*chi k
  let b := if J.orient = .right then j.val*period k-h else (j.val-1 : ℕ)*period k+h
  let A := (out (J.copies i) D K u q g).map (coverOut u)
  let B := (out (J.copies j) D K u q' g).map (coverOut u)
  (∃ r ∈ Ioo 0 1, ∃ t ∈ Ioo 0 1, ∃ v z : ℝ, 0 < J.orient.sign*(z-v) ∧ (A.part r 1).join (B.part 0 t) = linePiece v z) ∨
    (0 < b ∧ witness (outwardArrival K w u (Side.right.θ+π) g) J.orient b A B)

/-- The program with the tests pending at the source of the copy `i`, on a path from the seam. -/
def rem (T : Curve) (q : HitProgram) (i : Fin (J.letter.natAbs+1)) : HitProgram := pending q D u (T.through {src J i})

/-- **The path `T` of the program `q` from the seam to the opening.** -/
structure TailOk (q : HitProgram) (T : Curve) : Prop where
  simple : T.Simple
  start : T.start = seam J
  finish : T.finish = pole
  sub : T.trace ⊆ (fullLift K w u g).run '' Icc 0 ((fullLift K w u g).firstTime {seam J})
  pass : ∀ i, Pass J D K u g T i (rem J D u T q i)
  last : ∀ i j : Fin (J.letter.natAbs+1), i.val+1 = j.val → (run (J.copies i) D K u (rem J D u T q i) g).state.last = (rem J D u T q j).first - π
  cross : ∀ i j : Fin (J.letter.natAbs+1), i.val+1 = j.val → Cross J D K w u g i j (rem J D u T q i) (rem J D u T q j)
  germ : seam J = pt 0 → q ∈ HitProgram.dictionary D → (T.map (coverDisk u)).initialAgreement (origin q K w u g)

/-- **The bank `s` after the seam.** -/
structure BankOk (s : Side) : Prop where
  pass : ∀ i, Pass J D K u g (geometricBanks K w u g s) i (.extreme s)
  last : ∀ i j : Fin (J.letter.natAbs+1), i.val+1 = j.val → (run (J.copies i) D K u (.extreme s) g).state.last = s.θ
  cross : ∀ i j : Fin (J.letter.natAbs+1), i.val+1 = j.val → ¬ (s = .right ∧ (J.copies i).closing = J.stem.finish) → Cross J D K w u g i j (.extreme s) (.extreme s)
  first : ∀ i j : Fin (J.letter.natAbs+1), i.val+1 = j.val → s = .right → (J.copies i).closing = J.stem.finish →
    ((out (J.copies j) D K u (.extreme s) g).map (coverOut u)).initialAgreement (((geometricBanks K w u g s).after J.stem).map (coverOut u))

end Tail

/-- **69.3 for the part after the seam.** -/
def TailStep : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → D.forProfile w u →
  ∀ᵐ g ∂w.field K, ∀ J : SlitJourney, J.ofAccess K w u g → (∀ s, BankOk J D K w u g s) ∧
    ∀ q ∈ N69_1Fin.Pool, (∀ i l, q.tests = i::l → coverDisk u (seam J) ∉ pt '' D.tests i.2) → ∃ T, TailOk J D K w u g q T

end IGBlueprint.Lib.N69_4Fin
