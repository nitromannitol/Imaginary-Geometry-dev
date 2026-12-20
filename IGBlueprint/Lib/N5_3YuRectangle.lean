import IGBlueprint.Lib.N5_3RectangleReduction
import IGBlueprint.Lib.N3_2Orders

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib YuWays

/-- Exact zero-power Yu rectangle for the frozen arbitrary-word inputs.
This wrapper uses the existing named external External.Yu.prop_2_1
through N3_2.rectangle, with no added external assumption. -/
theorem all_word_rectangle {k d : ℝ} (hk : flowing k) (hd : 0 < d)
    {w v : Word} (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v)
    {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ c in A, holderDraw k v .right (d/lam k-2) c B ∂chordal k w) =
      ∫⁻ y in B, holderDraw k w .left (d/lam k-2) y A ∂chordal k v :=
  all_word_rectangle_of hk hd hw hv h (fun {u} hu hl hr ht {A B} hA hB =>
    N3_2.rectangle hk hu hl hr (sep_weight_gt hk.1 hd) ht hA hB) hA hB

end IGBlueprint.Lib.N5_3
