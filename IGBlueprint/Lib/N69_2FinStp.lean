import IGBlueprint.Lib.N69_2FinDefs
import IGBlueprint.Lib.N62_7FinDefs
import IGBlueprint.Lib.N65_4FinDefs

/-!
# Node 69.2: the copies as explicit objects, and the steps

`a` is the arrival of the lower ray from the target in outward coordinates, `n = a.index`, `S` its lift (the stem) with the end `lapAt l`,
`l = ζ + n - 1`, `0 < ζ < 1`. The copies are numbered `i = 0, …, |n|`. All of them are read in the one hydrodynamic coordinate of the slit of `a.stem`:

* `srcV`, `clsV`: the ports of the source and of the closing (the last copy closes at the pole), `gapV` their difference;
* `Rm a i`: the coordinate change from the outward half-plane of the copy (source `0`, closing `∞`), with the lift `alp a i` of the argument of its derivative;
* `stp a i`, `wrdV`, `fldV`, `chdV`: the data, the inward word, the inward field and the chord of the copy;
* `Ψ` with `Unfold u a S l Ψ`: the lift to the cover of the hydrodynamic chart. `cpy` is the copy, `jny` the journey.

The steps (each stands alone):
* `StemStep` (almost sure): the first landing is regular, and its lap and its landing integer are tied;
* `UnfoldStep` (deterministic): the chart of the slit lifts to a chart of the region between the stem and its translate;
* `SheetStep` (deterministic): the geometry, the word, the field and the calibration of each copy;
* `ChordStep` (almost sure): the chord of each copy runs from `0` to the pole in the closed half-plane;
* `ResumeStep` (almost sure): the lower bank goes on after the stem as the marked continuation;
* `PieceStep` (almost sure): the chord of each copy is the piece of the lifted radial path between its closing and its source.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)

/-! ### The copies in the coordinate of the slit -/

section Copies

variable (a : Arrival) (i : ℕ)

/-- The port of the source of the copy `i`: the seam for `i = 0`, then the corner at which the copy `i - 1` closes, from the other side. -/
def srcV : ℝ := if i = 0 then a.seam else a.port (if a.index < 0 then .right else .left)

/-- The port of the closing of every copy but the last. -/
def clsV : ℝ := a.port (if a.index < 0 then .left else .right)

def gapV : ℝ := clsV a - srcV a i

/-- The integer lap between the two ends of the genuine interval of the copy `i`. -/
def turnV : ℤ := if a.index < 0 then a.index + i else a.index - i

/-- The coordinate change: `0` to the source, `∞` to the closing. -/
def Rm : SphereMap := translate (srcV a i) ∘ (if i = a.index.natAbs then id else targetMap (gapV a i))

/-- The lift of the argument of its derivative, constant on each side of the old pole. -/
def alp (z : ℂ) : ℝ := (if i = a.index.natAbs then 0 else targetArgument (gapV a i) z) + fullTurn * turnV a i

/-- The outward data of the copy. -/
def stp : Steps :=
  ⟨fun x => a.slitData.value (value (Rm a i (realPt x))).re - chi a.k * alp a i x - a.θ * chi a.k,
    insert 0 (insert (-gapV a i) (a.slitData.changes.image fun y =>
      if i = a.index.natAbs then y - srcV a i else gapV a i * (y - srcV a i) / (gapV a i - (y - srcV a i))))⟩

def wrdV (K : ℝ) : Word := (stp a i).innerWord K

/-- The inward field of the copy. -/
def fldV : HField :=
  signedIn a.k (shift (coordField hWin (localCoord (Rm a i)) (alp a i) (chi a.k) a.unzipped) (-(a.θ * chi a.k)))

/-- The chord of the copy in the inward half-plane: from the closing `0` to the source `∞`. -/
def chdV (K : ℝ) : Curve := jointGraph ((K,wrdV a i K),fldV a i)

/-- The translation which takes the region of the first copy to the copy `i`. -/
def shfV : ℤ := if a.index < 0 then (i : ℤ) else -(i : ℤ)

/-- The chart of the copy `i`, for a lift `Ψ` of the hydrodynamic chart. -/
def chtV (Ψ : SphereMap) : SphereMap := coverShift (shfV a i) ∘ Ψ ∘ Rm a i ∘ exchange

end Copies

/-! ### The lifted chart -/

/-- **The lift `Ψ` of the chart of the slit.** Its image is the region between the stem `S` and its translate by one lap. The eastern bank of the slit
goes to the last part of `S`, the western bank to the last part of the translate, and the genuine points go to the laps between `l` and `l + 1`. -/
structure Unfold (u : ℂ) (a : Arrival) (S : Curve) (l : ℝ) (Ψ : SphereMap) : Prop where
  chart : Extended Ψ half (Ψ '' half)
  inj : InjOn Ψ (closure half)
  sub : Ψ '' half ⊆ half
  cover : EqOn (coverOut u ∘ Ψ) a.stem.hydroChart (closure half)
  east : Ψ (realPt (a.port .right)) = lapAt l
  west : Ψ (realPt (a.port .left)) = lapAt (l+1)
  right : (linePiece a.seam (a.port .right)).map Ψ = S.between (Ψ (realPt a.seam)) (lapAt l)
  left : (linePiece a.seam (a.port .left)).map Ψ = (S.map (coverShift 1)).between (Ψ (realPt a.seam)) (lapAt (l+1))
  common : Ψ (realPt a.seam) ∈ S.trace ∩ (S.map (coverShift 1)).trace
  last : ∀ z ∈ S.trace ∩ (S.map (coverShift 1)).trace,
    S.precedes z (Ψ (realPt a.seam)) ∧ (S.map (coverShift 1)).precedes z (Ψ (realPt a.seam))
  free : Ψ '' insert pole (realPt '' (Icc (a.port .left) (a.port .right))ᶜ) = lapAt '' Ioo l (l+1)
  pole : Ψ pole = lapAt a.index
  before : ∀ v > a.port .right, ∀ t ∈ Ioo l (l+1), Ψ (realPt v) = lapAt t → t < a.index
  after : ∀ v < a.port .left, ∀ t ∈ Ioo l (l+1), Ψ (realPt v) = lapAt t → (a.index : ℝ) < t

/-- What is used about the stem `S`, the lift of the first part of the lower bank, with the end at the lap `l`. -/
structure StemGood (u : ℂ) (a : Arrival) (S : Curve) (l : ℝ) : Prop where
  simple : S.Simple
  start : S.start = pt 0
  inner : S.openTrace ⊆ half
  finish : S.finish = lapAt l
  cont : ContinuousOn (coverDisk u) S.trace
  image : S.map (coverOut u) = a.stem
  seed : a.z = -u⁻¹
  hit : a.regularHit
  jump : a.jumpLaw
  seam : a.atSeam a.seam
  slit : Slit a.stem a.z a.x a.port a.seam
  lap : l - a.index + 1 ∈ Ioo (0 : ℝ) 1
  /-- The stem and its translate visit their common points in the same order. This is not true for every simple lift: the projection of `S` could cross itself.
  For a flow line it holds because the ray does not cross its past. -/
  order : ∀ x ∈ S.trace ∩ (S.map (coverShift 1)).trace, ∀ y ∈ S.trace ∩ (S.map (coverShift 1)).trace,
    S.precedes x y ↔ (S.map (coverShift 1)).precedes x y

/-! ### The journey -/

/-- The lower arrival. -/
abbrev low (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Arrival := outwardArrival K w u (Side.right.θ+π) g

/-- The stem. -/
abbrev stm (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Curve := (geometricBanks K w u g .right).through (frontier half \ {pt 0})

/-- The first lap of the copy `i`. -/
def lapV (a : Arrival) (l : ℝ) (i : ℕ) : ℝ := l + shfV a i

/-- The copy `i`, for a lift `Ψ` and a lift `α` of the argument. -/
def cpy (K : ℝ) (a : Arrival) (l : ℝ) (Ψ : SphereMap) (α : ℂ → ℝ) (i : ℕ) : SlitCopy where
  region := coverShift (shfV a i) '' (Ψ '' half)
  chart := chtV a i Ψ
  arg := α
  word := wrdV a i K
  source := chtV a i Ψ pole
  closing := chtV a i Ψ (pt 0)
  west := lapAt (lapV a l i + 1)
  east := lapAt (lapV a l i)

/-- The journey. -/
def jny (K : ℝ) (a : Arrival) (S : Curve) (l : ℝ) (Ψ : SphereMap) (α : ℕ → ℂ → ℝ) : SlitJourney where
  letter := a.index
  perimeter := l - a.index + 1
  stem := S
  copies i := cpy K a l Ψ (α i) i

/-! ### The steps -/

/-- **The first landing of the lower bank.** -/
def StemStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g → ∃ l, StemGood u (low K w u g) (stm K w u g) l

/-- **The lift of the chart of the slit** (deterministic). -/
def UnfoldStep : Prop := ∀ (u : ℂ) (a : Arrival) (S : Curve) (l : ℝ), u ∈ H → StemGood u a S l → ∃ Ψ, Unfold u a S l Ψ

/-- The clauses on one copy, without the chord. -/
structure SheetGood (K : ℝ) (u : ℂ) (g : HField) (a : Arrival) (l : ℝ) (C : SlitCopy) : Prop where
  strip : StripChart C.chart C.region C.closing C.source
  sub : C.region ⊆ half
  inj : InjOn (coverIn u) C.region
  arg : Lift H (localCoord (coverIn u ∘ C.chart)) C.arg
  laps : lapAt '' Ioo l (l+1) ⊆ frontier C.region
  legal : C.word.legal
  cal : C.calibrated K u g a l

/-- **The geometry, the word, the field and the calibration of each copy** (deterministic). -/
def SheetStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (g : HField) (S : Curve) (l : ℝ) (Ψ : SphereMap), narrow K → w.branching K → u ∈ H →
  StemGood u (low K w u g) S l → Unfold u (low K w u g) S l Ψ → ∀ i ≤ (low K w u g).index.natAbs, ∃ α : ℂ → ℝ,
    SheetGood K u g (low K w u g) (lapV (low K w u g) l i) (cpy K (low K w u g) l Ψ α i) ∧
      (cpy K (low K w u g) l Ψ α i).field K u g = fldV (low K w u g) i

/-- **The end points of the chords.** -/
def ChordStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, ∀ S l, StemGood u (low K w u g) S l → ∀ i ≤ (low K w u g).index.natAbs,
    let c := chdV (low K w u g) i K
    c.start = pt 0 ∧ c.finish = pole ∧ c.trace ⊆ closure half

/-- The marked continuation after the stem. -/
def Goes (u : ℂ) (a : Arrival) (S X : Curve) : Prop :=
  let s := a.chosen
  let f := shift (N62_7Fin.viewed N43_3Fin.flip a s) (s.sign*a.cornerShift s)
  let q := Outward.step a.k [foreverTurn 0 .right] (Outward.initial a.k (a.singleData s) f)
  S.StrictPrefix X ∧ ((X.after S).map (coverOut u)).initialAgreement (q.state.past.map (a.place s))

/-- **The lower bank goes on after the stem as the marked continuation.** -/
def ResumeStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g → Goes u (low K w u g) (stm K w u g) (geometricBanks K w u g .right)

/-- **The chord of a copy is the piece of the lifted radial path between its closing and its source.** -/
def PieceStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g → ∀ l Ψ, StemGood u (low K w u g) (stm K w u g) l →
    Unfold u (low K w u g) (stm K w u g) l Ψ → ∀ i ≤ (low K w u g).index.natAbs,
      let F := chtV (low K w u g) i Ψ
      (fullLift K w u g).precedes (F (pt 0)) (F pole) ∧
        (chdV (low K w u g) i K).map F = (fullLift K w u g).between (F (pt 0)) (F pole)

end IGBlueprint.Lib.N69_2Fin
