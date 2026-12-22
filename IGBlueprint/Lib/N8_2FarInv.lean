import IGBlueprint.Lib.N8_2Up
import IGBlueprint.Lib.N42_1ListCode

/-! # 8.2 row 12: the far lift of a word and its measurable left inverse

The changed upward pass reads the original word with one more left mark appended
(`N8_2Up.farLeft w x c = ⟨w.left ++ [(x, c)], w.right⟩`). On cursor states of the shape
`X × Word × Z` (N1's draft `CodedCursor = C(K, Sph) × Word × Bool × Curve`), the far lift
`liftW` changes only the word. Removing the last left mark (`dropW`) is a measurable left inverse,
which is what `N8_2ChainLift.tvLe_chain_lift_of_leftInv` needs.

* `measurable_dropLast`, `measurable_concat`: list operations for the padded-array sigma field.
* `dropFar`, `dropFar_farLeft`, `measurable_dropFar`, `measurable_farLeft`: on words.
* `liftW`, `dropW`, `dropW_liftW`, `measurable_liftW`, `measurable_dropW`: on cursor states. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace IGBlueprint.Lib.N8_2FarInv

open IGBlueprint IGBlueprint.Lib

section Lists

variable {A : Type} [MeasurableSpace A]

/-- Dropping the last entry is measurable. -/
theorem measurable_dropLast : Measurable (List.dropLast : List A → List A) := by
  apply measurable_comap_iff.2
  refine measurable_pi_iff.2 fun i => ?_
  simp only [Function.comp_apply, List.getElem?_dropLast]
  have hlen : Measurable fun l : List A => l.length - 1 :=
    (measurable_from_nat : Measurable fun n : ℕ => n - 1).comp N42_1ListCode.measurable_length
  exact Measurable.ite (measurableSet_lt measurable_const hlen) (N42_1ListCode.measurable_get i)
    measurable_const

/-- Appending a fixed last entry is measurable. -/
theorem measurable_concat (a : A) : Measurable fun l : List A => l ++ [a] := by
  apply measurable_comap_iff.2
  refine measurable_pi_iff.2 fun i => ?_
  simp only [Function.comp_apply, List.getElem?_append, List.getElem?_singleton]
  have hlen : Measurable fun l : List A => i - l.length :=
    (measurable_from_nat : Measurable fun n : ℕ => i - n).comp N42_1ListCode.measurable_length
  exact Measurable.ite (measurableSet_lt measurable_const N42_1ListCode.measurable_length)
    (N42_1ListCode.measurable_get i)
    (Measurable.ite (hlen (measurableSet_singleton 0)) measurable_const measurable_const)

end Lists

/-- Removing the last left mark: the left inverse of the far lift. -/
def dropFar (w : Word) : Word := ⟨w.left.dropLast, w.right⟩

theorem dropFar_farLeft (w : Word) (x c : ℝ) : dropFar (N8_2Up.farLeft w x c) = w := by
  cases w
  simp [dropFar, N8_2Up.farLeft]

theorem measurable_word_left : Measurable fun w : Word => w.left :=
  (comap_measurable fun w : Word => (w.left, w.right)).fst

theorem measurable_word_right : Measurable fun w : Word => w.right :=
  (comap_measurable fun w : Word => (w.left, w.right)).snd

theorem measurable_dropFar : Measurable dropFar := by
  apply measurable_comap_iff.2
  exact (measurable_dropLast.comp measurable_word_left).prodMk measurable_word_right

theorem measurable_farLeft (x c : ℝ) : Measurable fun w : Word => N8_2Up.farLeft w x c := by
  apply measurable_comap_iff.2
  exact ((measurable_concat (x, c)).comp measurable_word_left).prodMk measurable_word_right

section Cursor

variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]

/-- The far lift of a cursor state: only the word changes. -/
def liftW (x c : ℝ) (s : X × Word × Z) : X × Word × Z := (s.1, N8_2Up.farLeft s.2.1 x c, s.2.2)

/-- Its left inverse. -/
def dropW (s : X × Word × Z) : X × Word × Z := (s.1, dropFar s.2.1, s.2.2)

theorem dropW_liftW (x c : ℝ) (s : X × Word × Z) : dropW (liftW x c s) = s := by
  simp only [dropW, liftW, dropFar_farLeft, Prod.mk.eta]

theorem measurable_liftW (x c : ℝ) : Measurable (liftW (X := X) (Z := Z) x c) :=
  measurable_fst.prodMk
    (((measurable_farLeft x c).comp measurable_snd.fst).prodMk measurable_snd.snd)

theorem measurable_dropW : Measurable (dropW (X := X) (Z := Z)) :=
  measurable_fst.prodMk ((measurable_dropFar.comp measurable_snd.fst).prodMk measurable_snd.snd)

end Cursor

end IGBlueprint.Lib.N8_2FarInv
