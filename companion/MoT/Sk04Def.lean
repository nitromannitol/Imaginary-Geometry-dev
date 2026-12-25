import MoT.S04B1Def
import MoT.LevBasic
import MoT.SrfCut
import MoT.SrfLaws

/-!
# Words for the of Section 4

* `Grows`: the size of the part near the opening, as a function of the radius (4.L5);
* `excClock`, `excLaw`: the excursion measure of the radial path, read in the Bessel clock (4.B3);
* `block`, `blockRev`: a piece of a path between two times, forwards and backwards (4.B3);
* `SamePoints`: two enumerations of the same points (4.J1);
* `nthIn`, `nthOf`: the marks of a labelled collection which lie in a set, listed in the order of the labels (4.C2f).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk04

/-- `A x` is the size of the part at distance less than `x` from the opening: finite, continuous, strictly increasing, from `0` at the opening
to `∞` at the other end. -/
structure Grows (A : ℝ → ℝ≥0∞) : Prop where
  fin : ∀ x, A x < ⊤
  cont : ContinuousOn A (Ioi 0)
  mono : StrictMonoOn A (Ioi 0)
  zero : Tendsto A (𝓝[>] 0) (𝓝 0)
  top : Tendsto A atTop (𝓝 ⊤)

/-! ## Excursions in the Bessel clock -/

/-- A path `f` on the whole line with a finite total clock, read in the clock `dτ = (k v/4) e^{γ f} dx` as `U = e^{γ f/2}` (`S04B1.inClock`; zero at
time `0` and after the lifetime), together with its lifetime, the total clock. -/
def excClock (γ v : ℝ) (f : ℝ → ℝ) : C(ℝ≥0, ℝ) × ℝ≥0 :=
  (Lev.toC (S04B1.inClock γ v univ f), (∫ x, S04B1.speed γ v f x).toNNReal)

/-- The excursion measure `eq:excursion`, given by its maximum (`maxInt`, `hat`), read in the Bessel clock: a measure on pairs (excursion, lifetime),
like the marks `Lev.gapMark`. -/
def excLaw (γ v c : ℝ) : Measure (C(ℝ≥0, ℝ) × ℝ≥0) :=
  (twoSided.prod (maxInt v c)).map fun q => excClock γ v fun x => q.2 + hat v c q.1 x

/-- The piece of the path `x` on `[a,b]` with its duration, started at time zero, constant after its end. -/
def block (x : ℝ≥0 → ℝ) (a b : ℝ≥0) : ℝ≥0 × C(ℝ≥0, ℝ) := (b - a, Lev.toC fun s => x (a + min s (b - a)))

/-- The same piece read backwards. -/
def blockRev (x : ℝ≥0 → ℝ) (a b : ℝ≥0) : ℝ≥0 × C(ℝ≥0, ℝ) := (b - a, Lev.toC fun s => x (b - min s (b - a)))

/-! ## Enumerations -/

/-- The two enumerations list the same points, with the same multiplicities. -/
def SamePoints {X : Type} (r s : ℕ → Option X) : Prop :=
  ∃ e : {n // (r n).isSome} ≃ {n // (s n).isSome}, ∀ n : {n // (r n).isSome}, (r n).get n.2 = (s (e n)).get (e n).2

/-- The entry `i` is, in the order of the labels, the entry number `k` (`k = 0, 1, …`) among the entries with mark in `A`. -/
def IsNth (r : RawChain HField) (A : Set HField) (k i : ℕ) : Prop :=
  (r i).isSome ∧ fieldAt r i ∈ A ∧ {j | (r j).isSome ∧ fieldAt r j ∈ A ∧ lab r j < lab r i}.Finite ∧
    {j | (r j).isSome ∧ fieldAt r j ∈ A ∧ lab r j < lab r i}.ncard = k

/-- The list of the marks in `A` in the order of the labels: entry `k`, or `none` if there is no such entry. -/
def nthIn (r : RawChain HField) (A : Set HField) (k : ℕ) : Option HField :=
  if h : ∃ i, IsNth r A k i then some (fieldAt r h.choose) else none

/-- The sublist of a list of fields formed by the entries in `A`. -/
def nthOf (x : ℕ → Option HField) (A : Set HField) : ℕ → Option HField :=
  nthIn (fun j => (x j).map fun h => ((j : ℝ), h)) A

end MoT.Sk04
