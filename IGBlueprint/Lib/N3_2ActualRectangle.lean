import IGBlueprint.Lib.N3_2Orders
import IGBlueprint.Lib.N5_3PairOrder
import IGBlueprint.Lib.N5_3NormalizedHolder

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint YuWays

/-- The two adjacent marginals and their actual holder conditionals imply the
unweighted rectangle with precisely the word used by the reversal proof. -/
theorem adjacent_rectangle_of_holder_reads {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k a b : ℝ}
    (hk : flowing k) (ha : -2<a) (hb : -2<b) {L R : Ω→Curve}
    (hL : HasLawOn P L (adjLaw k a (b+2)))
    (hR : HasLawOn P R (adjLaw k (a+b+2) 0))
    (hRL : Conditional P L R (HolderLaw k (Word.adjacent (a+b+2) 0) .right b))
    (hLR : Conditional P R L (HolderLaw k (Word.adjacent a (b+2)) .left b))
    {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ c in A, holderDraw k (tildeWord (Word.adjacent a (b+2)) b) .right b c B
      ∂adjLaw k a (b+2)) =
      ∫⁻ y in B, holderDraw k (Word.adjacent a (b+2)) .left b y A ∂adjLaw k (a+b+2) 0 := by
  have hw : (Word.adjacent a (b+2)).legal := by
    refine ⟨ordered_adj _ _,fun s t ht=>?_⟩
    rw [cum_adjacent_side _ _ _ ht]
    cases s <;> simp [Side.select] <;> linarith
  have hv : (Word.adjacent (a+b+2) 0).legal := by
    refine ⟨ordered_adj _ _,fun s t ht=>?_⟩
    rw [cum_adjacent_side _ _ _ ht]
    cases s <;> simp [Side.select] <;> linarith
  have hcum (s : Side) (r : ℝ) (hr : 0≤r) :
      (tildeWord (Word.adjacent a (b+2)) b).cum s r=(Word.adjacent (a+b+2) 0).cum s r := by
    rw [cum_add_root _ _ _ hr,cum_adjacent_side _ _ _ hr,cum_adjacent_side _ _ _ hr]
    cases s <;> simp [Side.select] <;> ring
  have hdraw : holderDraw k (tildeWord (Word.adjacent a (b+2)) b) .right b =
      holderDraw k (Word.adjacent (a+b+2) 0) .right b :=
    funext (N5_3.holderDraw_congr hcum k .right b)
  rw [hdraw]
  exact N5_3.rectangle_of_holder_conditionals ⟨hk.1,hk.2.le⟩ hw hv hb hL hR hRL hLR hA hB

end IGBlueprint.Lib.N3_2
