import IGBlueprint.Bridges

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! All marked positions are in the input chart. Only the genuine
shore, when present, carries those marks. Interior neighbors have
cumulative zero. -/

def Word.more (w : Word) (a b : ℝ) : Word := ⟨(0,a)::w.left,(0,b)::w.right⟩

def Word.rechart (w : Word) (f : SphereMap) (s : Side) :=
  (w.atSide s).map fun m =>
    (if m.1 = 0 then 0 else preMark f s (realPt m.1), m.2)

def shoreLaw (k : ℝ) (w : Word) (x y : Curve) (l r : Bool) :=
  let f := betweenChart x y
  chordIn f k ⟨if l then w.rechart f .left else [], if r then w.rechart f .right else []⟩

def OrderedPair (u v : Curve) :=
  usable (u,v) ∧ Disjoint u.openTrace v.openTrace ∧
  Disjoint u.openTrace Side.right.physicalRay ∧ Disjoint v.openTrace Side.left.physicalRay

def Bichord (k : ℝ) (w : Word) (μ : Measure (Curve × Curve)) :=
  IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, OrderedPair z.1 z.2) ∧
  Given μ Prod.snd Prod.fst (fun y => shoreLaw k w (alongRay .left) y true false) ∧
  Given μ Prod.fst Prod.snd (fun x => shoreLaw k w x (alongRay .right) false true)

def BichordIn (f : SphereMap) (k : ℝ) (w : Word) (μ : Measure (Curve × Curve)) :=
  ∃ ν, Bichord k w ν ∧ HasLawOn ν (fun xy => (xy.1.map f,xy.2.map f)) μ

variable {n : ℕ}

def eraseAt (i : Fin n) (a : Fin n → Curve) := Function.update a i (Curve.const (pt 0))

def resample (k : ℝ) (w : Word) (i : Fin n) (a : Fin n → Curve) :=
  let l := if 0 < i.val then a ⟨i.val-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
            else alongRay .left
  let r := if h : i.val+1 < n then a ⟨i.val+1,h⟩ else alongRay .right
  shoreLaw k w l r (decide (i.val = 0)) (decide (i.val+1 = n))

def OrderedLaw (k : ℝ) (w : Word) (μ : Measure (Fin n → Curve)) :=
  IsProbabilityMeasure μ ∧ (∀ᵐ a ∂μ, ∀ i j, i < j → OrderedPair (a i) (a j)) ∧
  ∀ i, Given μ (eraseAt i) (fun a => a i) (resample k w i)

def OrderedIn (f : SphereMap) (k : ℝ) (w : Word) (μ : Measure (Fin n → Curve)) :=
  ∃ ν, OrderedLaw k w ν ∧ HasLawOn ν (fun a i => (a i).map f) μ

def Word.stack (w : Word) (i : Fin n) :=
  w.more (2*i.val) (2*(n-1-i.val : ℕ))

def stackGraph (k : ℝ) (w : Word) (h : HField) (i : Fin n) :=
  graphPath k (w.stack i) (shift h (-2 * i.val * lam k))

end IGBlueprint
