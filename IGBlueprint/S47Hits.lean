import IGBlueprint.RegularStarts
import IGBlueprint.Lib.N47_1

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Work on any compact interval of the augmented clock. A genuine
advance traverses the circle in its original order at unit speed.
The hitting rules are unchanged by increasing reparametrization of
positive stages. Thus they can also be read on directed curves. -/

structure HitBook where
  boundary : ℕ → ℂ
  marks : Finset ℂ

abbrev HitName := (ℚ × ℚ × ℚ) ⊕ ℕ
abbrev HitLog := List (HitName × ℝ)

namespace HitBook

def valid (d : HitBook) :=
  range d.boundary ⊆ circle \ (d.marks : Set ℂ) ∧ circle ⊆ closure (range d.boundary)

def tests (d : HitBook) : HitName → Set ℂ
  | .inl q =>
    let x := (q.1 : ℂ) + (q.2.1 : ℂ)*Complex.I
    if 0 < q.2.2 ∧ ‖x‖ + q.2.2 < 1 then Metric.closedBall x q.2.2 else ∅
  | .inr j => {d.boundary j}

def roundWalk (X : ℝ → ℂ) (a b : ℝ) :=
  a < b ∧ ContinuousOn X (Icc a b) ∧ MapsTo X (Icc a b) (closure D) ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → (X '' Icc s t).Nontrivial

def requests (d : HitBook) (X : ℝ → ℂ) (a b : ℝ) : HitLog → Prop
  | [] => a ≤ b
  | (i,t)::l => a < t ∧ IsLeast {s ∈ Icc a b | X s ∈ d.tests i} t ∧
      d.requests X t b l

def finish (a : ℝ) (l : HitLog) := (l.getLast?.map Prod.snd).getD a

def small (X : ℝ → ℂ) (a b ε : ℝ) (l : HitLog) :=
  let E := insert a (insert b ((Prod.snd) '' {e | e ∈ l}))
  ∀ s ∈ E, ∀ t ∈ E, s < t → Disjoint E (Ioo s t) →
    t-s < ε ∧ ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, dist (X u) (X v) < ε

/-- The auxiliary requests are idle and end after the chosen
entrance but before the pending first switch. The entries of l
preserve both the names and their actual first-hit times. -/
def implements (d : HitBook) (X : ℝ → ℂ) (a b : ℝ) :=
  ∀ s t, a ≤ s → s < t → t ≤ b → ∀ i v l,
    d.requests X s t ((i,v)::l) →
      ∃ h : HitLog, finish a h ∈ Ioo s v ∧ d.requests X a b (h ++ (i,v)::l)

end HitBook

/-- 47.1. The path need not be simple and entry need not be a stop.
The names of a finite list come from a single countable alphabet. -/
theorem n47_1 (d : HitBook) (hd : d.valid) (X : ℝ → ℂ) (a b : ℝ)
    (hx : HitBook.roundWalk X a b) :
    (Set.univ : Set (List HitName)).Countable ∧
    (∀ i, IsClosed (d.tests i)) ∧
    (∀ Y : ℝ → ℂ, ∀ c ∈ Icc a b, EqOn X Y (Icc a c) →
      ∀ l, d.requests X a c l ↔ d.requests Y a c l) ∧
    (∀ s t, a ≤ s → s < t → t ≤ b → ∀ ε : ℝ, 0 < ε →
      ∃ l : HitLog, d.requests X s t l ∧ HitBook.small X s t ε l) ∧
    d.implements X a b := by
  have hT : d.tests = Lib.N47.testsOf d.boundary := by
    funext i; cases i <;> rfl
  have hreq : ∀ (Y : ℝ → ℂ) (s t : ℝ) (l : HitLog),
      d.requests Y s t l ↔ Lib.N47.req d.tests Y s t l := by
    intro Y s t l
    induction l generalizing s with
    | nil => exact Iff.rfl
    | cons e l ih =>
      obtain ⟨i, v⟩ := e
      simp only [HitBook.requests, Lib.N47.req, ih]
  obtain ⟨hab, hc, hmap, hnt⟩ := hx
  have hclosed : ∀ i, IsClosed (d.tests i) := by
    intro i
    cases i with
    | inl q =>
      simp only [HitBook.tests]
      split_ifs
      · exact Metric.isClosed_closedBall
      · exact isClosed_empty
    | inr j => exact isClosed_singleton
  have htest : ∀ p q, a ≤ p → p < q → q ≤ b →
      ∃ i, X p ∉ d.tests i ∧ ∃ u ∈ Ioc p q, X u ∈ d.tests i := by
    intro p q hp hpq hq
    rw [hT]
    exact Lib.N47.exists_test d.boundary (fun x hx => (hd.1 hx).1) hd.2 X a b hc hmap hnt
      p q hp hpq hq
  refine ⟨Set.countable_univ, hclosed, ?_, ?_, ?_⟩
  · intro Y c _ hXY l
    rw [hreq, hreq]
    exact Lib.N47.req_congr l a hXY
  · intro s t hs hst ht ε hε
    obtain ⟨l, hl, hsm, -⟩ := Lib.N47.dense_lists X a b hc hclosed htest s t hs hst ht ε hε
    exact ⟨l, (hreq X s t l).mpr hl, hsm⟩
  · intro s t hs hst ht i v l hreq'
    rw [hreq] at hreq'
    obtain ⟨h, hh1, hh2⟩ :=
      Lib.N47.implements_of X a b hc hclosed htest s t hs hst ht i v l hreq'
    exact ⟨h, hh1, (hreq X a b _).mpr hh2⟩

end IGBlueprint
