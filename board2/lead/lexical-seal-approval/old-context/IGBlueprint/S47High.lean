import IGBlueprint.S47Tips

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def HitBook.reached (D : HitBook) : Curve → List (ℝ × HitName) → Prop
  | _, [] => True
  | X, (_,i)::l =>
    let A := pt '' D.tests i
    let t := X.firstTime A
    0 < t ∧ X.run t ∈ A ∧ D.reached (X.part t 1) l

/-- Lists involving zero time can be shortened at the same point.
Unavailable lists are omitted. Angles are rational in the original
physical interval, before centering. -/
def HitBook.ranges (D : HitBook) (W : HitProgram → Curve) :=
  closure (⋃ p ∈ HitProgram.dictionary D, ⋃ (_ : D.reached (W p) p.tests), (W p).trace)

def radialPath (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  (radialTarget K w u g).path

def highBanks (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField) : BankPair :=
  fun s => fromCenter D K w u (.extreme s) g

/-- The high regime has a single sheet over each point other
than the endpoint, even when there are pinches on the circle. -/
def upperProper (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) :=
  let P := w.field K
  let Z := highBanks D K w u
  let X := radialPath K w u
  let A := HitProgram.dictionary D ∪ range HitProgram.extreme
  A.Countable ∧ tippedWords D K w u ∅ A ∧
  Conditional P Z id (fun z => componentGraphs K w u z X) ∧
  ∀ᵐ g ∂P,
    (Z g).bandLaw K (X g) ∧ (Z g).inCover u (X g) ∧
    (Z g).contacts ∩ disc = {pt 0} ∧
    (X g).trace = D.ranges (fun p => fromCenter D K w u p g) ∧
    ∀ U a b f, StripChart f U a b →
      let F := f ∘ diskToHalf u
      let Y := (Z g).projected F
      let c := (X g).map F
      IsChord U a (f (pt u)) c ∧ Y.ordered c ∧ Y.closed = c.trace ∧
      Y.disks = (fun C => C.image F) '' (Z g).disks ∧
      c.trace = closure (⋃ p ∈ HitProgram.dictionary D,
        let W := fromCenter D K w u p g
        ⋃ (_ : D.reached W p.tests), (W.map F).trace)

/-- 47.4. The chart is fixed by the original opening and the
prescribed interior point. All component assertions use the
actual restriction of this one field and the actual traversal. -/
theorem n47_4 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : 8 ≤ K) (hw : w.branching K) (hu : u ∈ H) (hd : D.forProfile w u) :
    upperProper D K w u := by
  sorry

end IGBlueprint
