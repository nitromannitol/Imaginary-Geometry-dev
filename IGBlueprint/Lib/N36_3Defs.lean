import IGBlueprint.S36CLEData

/-!
# Node 36.3: the words of the node with the word and the force label free

`turn`, `occursAt`, `completesAt` and `loopsAt` are the words of 36.3 for any branching word `w`
and any force label `i` (at `cleWord K` and `i = 2` they are the frozen ones); `toDisk` reads the
closed half plane in the closed disk; `Structure` is what the proof of the paper reads off the
space filling curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

/-! ### The words of the node with the word and the force label free -/

def gapAt (r : Radial) (i : ℕ) (s : ℝ≥0) := r.W s + fullTurn - r.V i s

/-- A full turn of the gap. -/
def turn (r : Radial) (i : ℕ) (s t : ℝ≥0) :=
  s < t ∧ ((gapAt r i s = 0 ∧ gapAt r i t = fullTurn) ∨
    (gapAt r i s = fullTurn ∧ gapAt r i t = 0)) ∧
    ∀ u ∈ Ioo s t, gapAt r i u ∈ Ioo 0 fullTurn

/-- Any excursion of the gap, from an end to an end. -/
def excur (r : Radial) (i : ℕ) (s t : ℝ≥0) :=
  s < t ∧ (gapAt r i s = 0 ∨ gapAt r i s = fullTurn) ∧
    (gapAt r i t = 0 ∨ gapAt r i t = fullTurn) ∧
    ∀ u ∈ Ioo s t, gapAt r i u ∈ Ioo 0 fullTurn

variable (K : ℝ) (w : Word) (i : ℕ) (z : SeedList) (h : HField)

def occursAt (a : Excursion) :=
  turn (radialTarget K w (z a.index) h) i a.s a.t

def pieceAt (a : Excursion) (s t : ℝ≥0) :=
  let u := z a.index
  let r := radialTarget K w u h
  Curve.ofFun fun x => diskToHalf u (pt (r.tip (s+(t-s)*x.toNNReal)))

def stemAt (a : Excursion) := pieceAt K w z h a 0 a.s

def arcAt (a : Excursion) := pieceAt K w z h a a.s a.t

def sameBirthAt (a b : Excursion) :=
  stemAt K w z h a = stemAt K w z h b ∧
    ∃ p : Curve, p.Nontrivial ∧ p.Prefix (arcAt K w z h a) ∧ p.Prefix (arcAt K w z h b)

def completesAt (a : Excursion) (l : Curve) :=
  l.start = l.finish ∧ l.Nontrivial ∧
  (∀ b, occursAt K w i z h b → sameBirthAt K w z h a b → (arcAt K w z h b).Prefix l) ∧
  ∀ p, Curve.StrictPrefix p l →
    ∃ b, occursAt K w i z h b ∧ sameBirthAt K w z h a b ∧ p.Prefix (arcAt K w z h b)

/-- The completed loops, in the half plane. -/
def loopsAt : Set Curve :=
  {l | ∃ a, occursAt K w i z h a ∧ completesAt K w i z h a l}

/-- The closed half plane read in the closed disk. -/
def toDisk (x : Sph) : ℂ := x.elim 1 (fun v => (v - Complex.I)/(v + Complex.I))

/-- Every occurring turn has a completion. -/
def Completed := ∀ a, occursAt K w i z h a → ∃ l, completesAt K w i z h a l

/-- Finitely many loops of each size, measured in the disk. -/
def Small := ∀ δ : ℝ, 0 < δ →
  {l ∈ loopsAt K w i z h | δ ≤ Metric.diam (toDisk '' l.trace)}.Finite

/-- The branch of probe `q` read in the disk. -/
def diskPath (q : ℕ) (t : ℝ≥0) : ℂ :=
  toDisk (diskToHalf (z q) (pt ((radialTarget K w (z q) h).tip t)))

/-- What the paper reads off the filling `F`: each loop lies in the closure of its birth domain
`dom`, a remaining component of `F`; every probe `q` of that domain leaves the birth point on an
excursion `birth, stop`, and the rest of the loop lies beyond one remaining component `far`
(empty when the excursion closes the loop). -/
def Structure (F : Curve) : Prop :=
  ∃ (dom : Curve → Set Sph) (birth stop : Curve → ℕ → ℝ≥0) (far : Curve → ℕ → Set Sph),
    (∀ l ∈ loopsAt K w i z h,
      (∃ σ ∈ unitInterval, IsComp (F.remaining half σ) (dom l)) ∧ l.trace ⊆ closure (dom l)) ∧
    (∀ l ∈ loopsAt K w i z h, ∀ q, pt (z q) ∈ dom l →
      excur (radialTarget K w (z q) h) i (birth l q) (stop l q) ∧
      (far l q = ∅ ∨ ∃ τ ∈ unitInterval, IsComp (F.remaining half τ) (far l q)) ∧
      Metric.diam (toDisk '' l.trace) ≤
        Metric.diam (diskPath K w z h q '' Icc (birth l q) (stop l q)) +
          Metric.diam (toDisk '' far l q)) ∧
    ∀ l ∈ loopsAt K w i z h, ∀ l' ∈ loopsAt K w i z h, l ≠ l' →
      ∀ q, pt (z q) ∈ dom l → pt (z q) ∈ dom l' →
        birth l q ≠ birth l' q ∧ Disjoint (far l q) (far l' q)

end IGBlueprint.Lib.N36_3
