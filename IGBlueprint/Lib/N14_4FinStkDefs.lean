import IGBlueprint.Lib.N14_4Stack
import IGBlueprint.Lib.N14_4TailFiber

/-!
# Node 14.4, step 5: the stack of flow lines is an ordered law

`StackLaw k`: the law of the stack of `n ≥ 2` flow lines of one field satisfies `OrderedLaw`. The parts:

* `OrderAll`: any two lines are an ordered pair.
* `Sides`: given one line, the lines on its left and the lines on its right are independent.
* `EndL`, `EndR`: the law of the first (last) line given its neighbour. `Inner`: the law of an inner line given its two neighbours.

The assembly is in `N14_4FinStkAsm.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical

namespace IGBlueprint.Lib.N14_4FinStk
open IGBlueprint

/-- The field of the first line. -/
def fld (k : ℝ) (w : Word) (n : ℕ) : Measure HField := (w.more 0 (2 * (n - 1 : ℕ))).field k

/-- The stack. -/
def stk (k : ℝ) (w : Word) (n : ℕ) : HField → Fin n → Curve := fun h i => stackGraph k w h i

/-- **The law of the stack.** -/
def StackLaw (k : ℝ) : Prop := ∀ w : Word, w.legal → ∀ n : ℕ, 2 ≤ n → OrderedLaw k w ((fld k w n).map (stk k w n))

/-- The coordinates in `s`; the others are constant. -/
def part {n : ℕ} (s : Set (Fin n)) (a : Fin n → Curve) : Fin n → Curve := fun m => if m ∈ s then a m else Curve.const (pt 0)

instance isProb (k : ℝ) (w : Word) (n : ℕ) : IsProbabilityMeasure (fld k w n) :=
  N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (N37_3.locInt_mean k _)

/-- The conditional law of the field given the line `z`. -/
def fib (k : ℝ) (w : Word) (n : ℕ) (z : Fin n) : Kernel Curve HField :=
  condDistrib id (fun h => stk k w n h z) (fld k w n)

/-- Any two lines are an ordered pair. -/
def OrderAll (k : ℝ) : Prop := ∀ w : Word, w.legal → ∀ (n : ℕ) (i j : Fin n), i < j →
  ∀ᵐ h ∂fld k w n, OrderedPair (stk k w n h i) (stk k w n h j)

/-- **Given one line, the two sides are independent.** -/
def Sides (k : ℝ) : Prop := ∀ w : Word, w.legal → ∀ (n : ℕ) (z : Fin n), ∀ᵐ c ∂(fld k w n).map (fun h => stk k w n h z),
  IndepFun (fun h => part {m | m < z} (stk k w n h)) (fun h => part {m | z < m} (stk k w n h)) (fib k w n z c)

/-- The first line given the second one. -/
def EndL (k : ℝ) : Prop := ∀ w : Word, w.legal → ∀ (n : ℕ) (i j : Fin n), i.val = 0 → j.val = 1 →
  Given (fld k w n) (fun h => stk k w n h j) (fun h => stk k w n h i) fun y => shoreLaw k w (alongRay .left) y true false

/-- The last line given the last but one. -/
def EndR (k : ℝ) : Prop := ∀ w : Word, w.legal → ∀ (n : ℕ) (i j : Fin n), i.val + 1 = j.val → j.val + 1 = n →
  Given (fld k w n) (fun h => stk k w n h i) (fun h => stk k w n h j) fun x => shoreLaw k w x (alongRay .right) false true

/-- An inner line given its two neighbours. -/
def Inner (k : ℝ) : Prop := ∀ w : Word, w.legal → ∀ (n : ℕ) (l i r : Fin n), l.val + 1 = i.val → i.val + 1 = r.val →
  Given (fld k w n) (fun h => (stk k w n h l, stk k w n h r)) (fun h => stk k w n h i) fun x => shoreLaw k w x.1 x.2 false false

theorem stk_meas {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (n : ℕ) (i : Fin n) : Measurable fun h => stk k w n h i :=
  (N15_6.fieldGraph_graphPath hk (N14_1.ordered_more' hw _ _)).1.comp (N14_1.measurable_shift_c _)

theorem stk_measurable {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (n : ℕ) : Measurable (stk k w n) :=
  measurable_pi_iff.2 fun i => stk_meas hk hw n i

theorem part_meas {n : ℕ} (s : Set (Fin n)) : Measurable (part s) := by
  refine measurable_pi_iff.2 fun m => ?_
  unfold part
  by_cases h : m ∈ s
  · simp only [h, ite_true]; exact measurable_pi_apply m
  · simp only [h, ite_false]; exact measurable_const

end IGBlueprint.Lib.N14_4FinStk
